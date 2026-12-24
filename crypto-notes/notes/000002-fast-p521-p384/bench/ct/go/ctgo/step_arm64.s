#include "textflag.h"

TEXT ·begin(SB),NOSPLIT,$0-8
	MOVD a+0(FP), R0
	RET

TEXT ·between(SB),NOSPLIT,$0-0
	RET

TEXT ·end(SB),NOSPLIT,$0-8
	MOVD status+0(FP), R0
	RET
