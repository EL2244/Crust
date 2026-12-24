//go:build !purego

#include "textflag.h"

#define FILL(i, a, b, c, d) VMOVDQU64 (328+64*i)(AX), a; VMOVDQU64 (392+64*i)(AX), b; VMOVDQU64 (456+64*i)(AX), c; VMOVDQU64 (520+64*i)(AX), d
#define MASKS(at, a, b, c, d) KMOVW at(AX), a; KMOVW (at+8)(AX), b; KMOVW (at+16)(AX), c; KMOVW (at+24)(AX), d
#define LOAD(at, a, b, c, d) MOVQ at(AX), a; MOVQ (at+8)(AX), b; MOVQ (at+16)(AX), c; MOVQ (at+24)(AX), d
#define SAVE(at, a, b, c, d) MOVQ a, at(AX); MOVQ b, (at+8)(AX); MOVQ c, (at+16)(AX); MOVQ d, (at+24)(AX)
#define MASK(i, k) KMOVW k, BX; MOVQ BX, (264+8*i)(AX)
#define KEEP(i, a, b, c, d) VMOVDQU64 a, (328+64*i)(AX); VMOVDQU64 b, (392+64*i)(AX); VMOVDQU64 c, (456+64*i)(AX); VMOVDQU64 d, (520+64*i)(AX)

// func call(entry uintptr, args *[10]uintptr, before, after *State)
TEXT ·call(SB), 0, $88-32
	MOVQ args+8(FP), SI
	MOVQ SP, DI
	MOVQ $10, CX
	REP; MOVSQ
	MOVQ before+16(FP), AX
	MOVQ 256(AX), BX
	ANDQ $0x8d5, BX // the flags of arithmetic
	PUSHQ BX
	POPFQ
	FILL(0, Z0, Z1, Z2, Z3)
	FILL(4, Z4, Z5, Z6, Z7)
	FILL(8, Z8, Z9, Z10, Z11)
	FILL(12, Z12, Z13, Z14, Z15)
	FILL(16, Z16, Z17, Z18, Z19)
	FILL(20, Z20, Z21, Z22, Z23)
	FILL(24, Z24, Z25, Z26, Z27)
	FILL(28, Z28, Z29, Z30, Z31)
	MASKS(264, K0, K1, K2, K3)
	MASKS(296, K4, K5, K6, K7)
	LOAD(0, BX, CX, DX, BX)
	LOAD(32, BP, BP, SI, DI)
	LOAD(64, R8, R9, R10, R11)
	LOAD(96, R12, R13, R14, R15)
	MOVQ (AX), AX
	MOVQ entry+0(FP), BP
	CALL BP
	MOVQ AX, 80(SP)
	MOVQ after+24(FP), AX
	SAVE(0, BX, CX, DX, BX)
	SAVE(32, BP, BP, SI, DI)
	SAVE(64, R8, R9, R10, R11)
	SAVE(96, R12, R13, R14, R15)
	MOVQ 80(SP), BX
	MOVQ BX, (AX)
	PUSHFQ
	POPQ BX
	MOVQ BX, 256(AX)
	MASK(0, K0)
	MASK(1, K1)
	MASK(2, K2)
	MASK(3, K3)
	MASK(4, K4)
	MASK(5, K5)
	MASK(6, K6)
	MASK(7, K7)
	KEEP(0, Z0, Z1, Z2, Z3)
	KEEP(4, Z4, Z5, Z6, Z7)
	KEEP(8, Z8, Z9, Z10, Z11)
	KEEP(12, Z12, Z13, Z14, Z15)
	KEEP(16, Z16, Z17, Z18, Z19)
	KEEP(20, Z20, Z21, Z22, Z23)
	KEEP(24, Z24, Z25, Z26, Z27)
	KEEP(28, Z28, Z29, Z30, Z31)
	VZEROUPPER
	MOVQ SP, SI
	MOVQ args+8(FP), DI
	MOVQ $10, CX
	REP; MOVSQ
	RET
