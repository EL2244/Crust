//go:build !purego

#include "textflag.h"

// func SwapMXCSR(next uint32) (old uint32)
TEXT ·SwapMXCSR(SB), NOSPLIT, $0-12
	STMXCSR old+8(FP)
	LDMXCSR next+0(FP)
	RET
