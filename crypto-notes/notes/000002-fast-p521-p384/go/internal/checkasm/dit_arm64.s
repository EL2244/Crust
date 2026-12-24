//go:build !purego

#include "textflag.h"

// func DIT() uint64
TEXT ·DIT(SB), NOSPLIT, $0-8
	MRS  DIT, R0
	MOVD R0, ret+0(FP)
	RET
