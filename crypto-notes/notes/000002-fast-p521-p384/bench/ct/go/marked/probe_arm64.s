//go:build ct && darwin

#include "textflag.h"

TEXT ·flush(SB),NOSPLIT,$0-8
	MOVD p+0(FP), R0
	WORD $0xd50b7e20 // dc civac, x0
	RET

TEXT ·fence(SB),NOSPLIT,$0-0
	DSB $15
	ISB $15
	RET

TEXT ·touch(SB),NOSPLIT,$0-8
	MOVD p+0(FP), R0
	MOVBU (R0), R0
	RET

TEXT ·spin(SB),NOSPLIT,$0-8
	MOVD n+0(FP), R0
l:	SUBS $1, R0
	BHI l
	RET

TEXT ·setDIT(SB),NOSPLIT,$0-0
	WORD $0xd503415f // msr dit, #1
	DSB $7
	ISB $15
	RET

TEXT ·put(SB),NOSPLIT,$0-16
	MOVD p+0(FP), R0
	MOVD v+8(FP), R1
	MOVD R1, (R0)
	RET

TEXT ·get(SB),NOSPLIT,$0-16
	MOVD p+0(FP), R0
	MOVD (R0), R0
	MOVD R0, ret+8(FP)
	RET

TEXT ·reload(SB),NOSPLIT,$0-24
	MOVD p+0(FP), R0
	MOVD q+8(FP), R1
	MOVBU (R1), R2
	DSB $15
	ISB $15
	MRS CNTVCT_EL0, R3
	ISB $15
	MOVBU (R0), R2
	DSB $15
	ISB $15
	MRS CNTVCT_EL0, R4
	SUB R3, R4
	MOVD R4, ret+16(FP)
	RET

TEXT ·add0(SB),NOSPLIT,$0-8
	MOVD p+0(FP), R0
	LDADDALD ZR, (R0), R1
	RET

TEXT ·ticks(SB),NOSPLIT,$0-8
	ISB $15
	MRS CNTVCT_EL0, R0
	ISB $15
	MOVD R0, ret+0(FP)
	RET
