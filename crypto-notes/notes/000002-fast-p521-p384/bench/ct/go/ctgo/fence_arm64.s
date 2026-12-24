#include "textflag.h"

TEXT ·fence(SB),NOSPLIT,$0-0
	DSB $0xb
	ISB $15
	RET
