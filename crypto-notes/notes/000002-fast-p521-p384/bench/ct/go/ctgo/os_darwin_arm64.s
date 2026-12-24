#include "textflag.h"

#define N8 NOOP; NOOP; NOOP; NOOP; NOOP; NOOP; NOOP; NOOP
#define N40 N8; N8; N8; N8; N8
#define I1 AND R3, R0; ORR R4, R0; UDIV R5, R0, R0
#define I4 I1; I1; I1; I1
#define I16 I4; I4; I4; I4

TEXT ·nops(SB),NOSPLIT,$0-8
	MOVD n+0(FP), R8
	PCALIGN $64
loop:
	N40; N40; N40; N40
	SUB  $1, R8
	CBNZ R8, loop
	RET

TEXT ·integers(SB),NOSPLIT,$0-8
	MOVD unit+0(FP), R2
	MOVD ·steps(SB), R1
	MOVD ZR, R0
	MOVD ZR, R3
	MOVD $3, R5
	DSB  $0xb
	ISB  $15
loop:
	MOVD 64(R1), R4; I1
	MOVD 72(R1), R4; I4
	MOVD 80(R1), R4; I16
	MOVD 88(R1), R4; I16; I16; I16; I16
	SUB  $1, R2
	CBNZ R2, loop
	RET
