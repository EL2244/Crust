#include "textflag.h"

// func Choose(p *uint64, x uint64) uint64
TEXT ·Choose(SB), NOSPLIT, $0-24
	MOVQ    p+0(FP), BX
	MOVQ    x+8(FP), AX
	TESTQ   AX, AX
	CMOVQNE (BX), AX
	MOVQ    AX, ret+16(FP)
	RET

// func Sum(p *uint64, n int) uint64
TEXT ·Sum(SB), NOSPLIT, $0-24
	MOVQ p+0(FP), BX
	MOVQ n+8(FP), CX
	XORL AX, AX

next:
	ADDQ -8(BX)(CX*8), AX
	DECQ CX
	JNE  next
	MOVQ AX, ret+16(FP)
	RET
