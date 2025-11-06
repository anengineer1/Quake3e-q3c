/*
===========================================================================
Copyright (C) 1999-2005 Id Software, Inc.
Copyright (C) 2011-2021 Quake3e project

This file is part of Quake III Arena source code.

Quake III Arena source code is free software; you can redistribute it
and/or modify it under the terms of the GNU General Public License as
published by the Free Software Foundation; either version 2 of the License,
or (at your option) any later version.

Quake III Arena source code is distributed in the hope that it will be
useful, but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with Quake III Arena source code; if not, write to the Free Software
Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA  02110-1301  USA
===========================================================================
*/

// load time compiler and execution environment for ppc64
// with dynamic register allocation and various optimizations

#include "q_shared.h"
#include "vm_local.h"
#include "../ui/ui_public.h"
#include "../cgame/cg_public.h"
#include "../game/g_public.h"

#ifdef _WIN32
#include <windows.h>
#endif

#ifdef __FreeBSD__
#include <sys/types.h>
#endif

#ifndef _WIN32
#include <sys/mman.h> // for PROT_ stuff
#endif

/* need this on NX enabled systems (i386 with PAE kernel or noexec32=on x86_64) */
#if defined(__linux__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__APPLE__)
#define VM_X86_MMAP
#endif

#define NUM_PASSES 1

#define DEBUG_VM

#define DYN_ALLOC_RX
#define DYN_ALLOC_SX

#define CONST_CACHE_RX
#define CONST_CACHE_SX

#define REGS_OPTIMIZE
#define ADDR_OPTIMIZE
#define LOAD_OPTIMIZE
#define FPU_OPTIMIZE
#define CONST_OPTIMIZE
#define RET_OPTIMIZE   // increases code size
#define MACRO_OPTIMIZE // slows down a bit?

// allow sharing both variables and constants in registers
#define REG_TYPE_MASK
// number of variables/memory mappings per register
#define REG_MAP_COUNT 4
// General purpose registers
// R0, R3..R12 can be used as scratch registers
#define R0	0 // volatile, return value
#define R1	1 // stack pointer
#define R2	2 // TOC pointer
#define R3	3 // volatile, scratch
#define R4	4 // volatile, scratch
#define R5	5 // volatile, scratch
#define R6	6 // volatile, scratch
#define R7	7 // volatile, scratch
#define R8	8 // volatile, scratch
#define R9	9  // volatile, scratch
#define R10	10 // volatile, scratch
#define R11	11 // volatile, scratch
#define R12	12 // volatile, scratch, used as Link Register
#define R13	13 // thread pointer
#define R14	14 // non-volatile, litBase
#define R15	15 // non-volatile, vmBase
#define R16	16 // non-volatile, opStack
#define R17	17 // non-volatile, opStackTop
#define R18	18 // non-volatile, instructionPointers
#define R19	19 // non-volatile, programStack
#define R20	20 // non-volatile, programStackBottom
#define R21	21 // non-volatile, dataBase
#define R22	22 // non-volatile, dataMask
#define R23	23 // non-volatile, procBase
#define R24	24 // non-volatile
#define R25	25 // non-volatile
#define R26	26 // non-volatile
#define R27	27 // non-volatile
#define R28	28 // non-volatile
#define R29	29 // non-volatile
#define R30	30 // non-volatile
#define R31	31 // non-volatile, Frame Pointer


#define FP	R31
#define SP	R1
#define LR R12


typedef enum {
  FUNC_ENTR,
  FUNC_BCPY,
  FUNC_CALL,
  FUNC_SYSC,
  FUNC_SYSF,
  FUNC_PSOF,
  FUNC_OSOF,
  FUNC_BADJ,
  FUNC_OUTJ,
  FUNC_BADR,
  FUNC_BADW,
  OFFSET_T_LAST
} offset_t;

static uint32_t *code;
static uint32_t compiledOfs;

static  instruction_t *inst = NULL;

static	uint32_t	ip;
static	uint32_t	pass;
static	uint32_t	savedOffset[ OFFSET_T_LAST ];


typedef struct var_addr_s {
	int32_t addr; // variable address/offset
	uint8_t base; // procBase or dataBase register, ranges should NOT overlap
	uint8_t size; // 1,2,4
} var_addr_t;


typedef struct reg_s {
	int type_mask;
	struct {
		uint32_t value;
	} cnst;
	// register value can be mapped to many memory regions
	struct {
		var_addr_t map[REG_MAP_COUNT];
		unsigned idx; // next allocation slot
	} vars;
	uint32_t ip; // ip of last reference
	int refcnt;  // reference counter
	ext_t ext;	 // zero/sign-extension flags
} reg_t;

// array sizes for cached/meta registers
#define NUM_RX_REGS 11 // [R0, R3..R12]
#define NUM_SX_REGS 32 // [S0..S31]

static int opstack;
static opstack_t opstackv[PROC_OPSTACK_SIZE + 1];

// cached register values

static reg_t rx_regs[NUM_RX_REGS];
static reg_t sx_regs[NUM_SX_REGS];

// masked register can't be allocated or flushed to opStack on register pressure

static int32_t rx_mask[NUM_RX_REGS];
static int32_t sx_mask[NUM_SX_REGS];



// work on here
static void init_opstack( void )
{
	opstack = 0;

	Com_Memset( &rx_mask[0], 0, sizeof( rx_mask ) );
	Com_Memset( &sx_mask[0], 0, sizeof( sx_mask ) );

	Com_Memset( &opstackv[0], 0, sizeof( opstackv ) );

	Com_Memset( &rx_regs[0], 0, sizeof( rx_regs ) );
	Com_Memset( &sx_regs[0], 0, sizeof( sx_regs ) );
}

static void VM_FreeBuffers( void )
{
	// should be freed in reversed allocation order
	//if ( instructionOffsets ) {
	//	Z_Free( instructionOffsets );
	//	instructionOffsets = NULL;
	//}

	if ( inst ) {
		Z_Free( inst );
		inst = NULL; // we will follow the aarch64 approach and not use instructionOffsets from x86 at the moment
	}
}

qboolean VM_Compile(vm_t *vm, vmHeader_t *header)
{
    	instruction_t *ci;
	const char *errMsg;
	uint32_t *litBase;
	uint32_t rx[4], imm;
	uint32_t sx[3];
	int proc_base;
        int proc_len;
        // something perhaps we cannot do this
#ifdef RET_OPTIMIZE 
 	int proc_end;
#endif
	var_addr_t var;
	reg_t *reg;
	int i;

    
	inst = (instruction_t*)Z_Malloc( (header->instructionCount + 8 ) * sizeof( instruction_t ) );
	//instructionOffsets = (uint32_t*)Z_Malloc( header->instructionCount * sizeof( uint32_t ) );

	errMsg = VM_LoadInstructions( (byte *) header + header->codeOffset, header->codeLength, header->instructionCount, inst );
	if ( !errMsg ) {
		errMsg = VM_CheckInstructions( inst, vm->instructionCount, vm->jumpTableTargets, vm->numJumpTableTargets, vm->exactDataLength );
	}

	if ( errMsg ) {
		VM_FreeBuffers();
		Com_Printf( S_COLOR_YELLOW "%s(%s) error: %s\n", __func__, vm->name, errMsg );
		return qfalse;
	}

	if ( !vm->instructionPointers ) {
		vm->instructionPointers = Hunk_Alloc( header->instructionCount * sizeof(vm->instructionPointers[0]), h_high );
	}

        VM_ReplaceInstructions(vm, inst);

    	litBase = NULL;
#ifdef USE_LITERAL_POOL
	VM_InitLiterals();
#endif

	memset( savedOffset, 0, sizeof( savedOffset ) );

	code = NULL;
	vm->codeBase.ptr = NULL;

	for ( pass = 0; pass < NUM_PASSES; pass++ ) {
__recompile:

	// translate all instructions
	ip = 0;
	compiledOfs = 0;

	proc_base = -1;
	proc_len = 0;
#ifdef RET_OPTIMIZE
	proc_end = 0;
#endif

        init_opstack();
	}    
}
