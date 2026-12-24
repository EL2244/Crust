#include "textflag.h"

// The timed pieces of sample.c.

#define N4 NOOP; NOOP; NOOP; NOOP
#define N20 N4; N4; N4; N4; N4
#define N100 N20; N20; N20; N20; N20
#define M4 MUL R0, R0, R0; MUL R0, R0, R0; MUL R0, R0, R0; MUL R0, R0, R0
#define M24 M4; M4; M4; M4; M4; M4
#define A10 ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0; ADD R1, R0
#define D1 FDIVD F0, F2, F0
#define D4 D1; D1; D1; D1
#define D16 D4; D4; D4; D4
#define L1 MOVD (R0), R0
#define L4 L1; L1; L1; L1
#define L16 L4; L4; L4; L4

TEXT ·ticks(SB),NOSPLIT,$0-8
	MOVD ·clock(SB), R1
	CMP  $1, R1
	BNE  other
	MOVD ·counter(SB), R2
	MOVWU 12(R2), R2 // the index: 32 is the cycle counter
	CMP  $32, R2
	BNE  event
	ISB  $15
	MRS  PMCCNTR_EL0, R0
done:
	ISB  $15
	MOVD R0, ret+0(FP)
	RET
event:
	SUB  $1, R2
	MSR  R2, PMSELR_EL0
	ISB  $15
	MRS  PMXEVCNTR_EL0, R0
	B    done
other:
	BHI  fake
	ISB  $15
	MRS  CNTVCT_EL0, R0
	B    done
fake:
	MOVD $·fake(SB), R3
	LDP  (R3), (R0, R1)
	MOVD $6364136223846793005, R2
	MUL  R2, R1
	ADD  $1, R1
	ADD  R1>>59, R0
	ADD  $4000, R0
	STP  (R0, R1), (R3)
	MOVD R0, ret+0(FP)
	RET

TEXT ·chain(SB),NOSPLIT,$0-0
	MOVD $1, R0
	MOVD $1, R1
	MOVD $30, R2
loop:
	A10; A10; A10; A10; A10; A10; A10; A10; A10; A10
	SUB  $1, R2
	CBNZ R2, loop
	RET

TEXT ·probe180(SB),NOSPLIT,$0-0
	MOVD $8, R2
	PCALIGN $64
loop:
	MOVD $7, R0
	M24; N100; N20; N20; N20; N20
	SUB  $1, R2
	CBNZ R2, loop
	RET

TEXT ·probe400(SB),NOSPLIT,$0-0
	MOVD $8, R2
	PCALIGN $64
loop:
	MOVD $7, R0
	M24; N100; N100; N100; N100
	SUB  $1, R2
	CBNZ R2, loop
	RET

#define DIVGROUP(i) FMOVD i(R1), F1; FMULD F1, F1, F2; FMULD F3, F0, F0; FADDD F1, F0, F0

TEXT ·divisions(SB),NOSPLIT,$0-8
	MOVD unit+0(FP), R2
	MOVD ·steps(SB), R1
	FMOVD ZR, F0
	FMOVD ZR, F3
	DSB  $0xb
	ISB  $15
loop:
	DIVGROUP(0); D1
	DIVGROUP(8); D4
	DIVGROUP(16); D16
	DIVGROUP(24); D16; D16; D16; D16
	SUB  $1, R2
	CBNZ R2, loop
	RET

#define LOADGROUP(i) AND R3, R0; MOVD i(R1), R4; ADD R4, R0

TEXT ·loads(SB),NOSPLIT,$0-8
	MOVD unit+0(FP), R2
	MOVD ·steps(SB), R1
	MOVBU 128(R1), R0
	MOVBU 192(R1), R4
	ADD  R4, R0
	MOVD ZR, R3
	DSB  $0xb
	ISB  $15
loop:
	LOADGROUP(32); L1
	LOADGROUP(40); L4
	LOADGROUP(48); L16
	LOADGROUP(56); L16; L16; L16; L16
	SUB  $1, R2
	CBNZ R2, loop
	RET

TEXT ·setcsr(SB),NOSPLIT,$0-4
	RET
