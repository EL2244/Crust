#include "textflag.h"

// begin traps if the process is traced; steptaint then takes it over.
TEXT ·begin(SB),NOSPLIT,$0-8
	MOVQ a+0(FP), AX
	CMPB ·traced(SB), $0
	JEQ  2(PC)
	BYTE $0xcc
	RET

TEXT ·between(SB),NOSPLIT,$0-0
	RET

TEXT ·end(SB),NOSPLIT,$0-8
	MOVQ status+0(FP), AX
	RET
