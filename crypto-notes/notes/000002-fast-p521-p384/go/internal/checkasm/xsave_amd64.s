#include "textflag.h"

// func MasksAt() uint32
TEXT ·MasksAt(SB), NOSPLIT, $0-4
	MOVL $13, AX
	MOVL $5, CX
	CPUID
	MOVL BX, ret+0(FP)
	RET
