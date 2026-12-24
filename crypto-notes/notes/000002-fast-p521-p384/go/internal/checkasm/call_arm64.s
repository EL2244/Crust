//go:build !purego

#include "textflag.h"

#define GET(a) VLD1 (R30), [a.D2]; ADD $64, R30
#define FILL(a, b, c, d) GET(a); GET(b); GET(c); GET(d)
#define LOAD(a, b, c, d) LDP.P 16(R30), (a, b); LDP.P 16(R30), (c, d)
#define SAVE(a, b, c, d) STP.P (a, b), 16(R30); STP.P (c, d), 16(R30)
#define ONE(a) VST1 [a.D2], (R30); ADD $64, R30
#define KEEP(a, b, c, d) ONE(a); ONE(b); ONE(c); ONE(d)
#define COPY LDP.P 16(R0), (R2, R3); STP.P (R2, R3), 16(R1)

// func call(entry uintptr, args *[10]uintptr, before, after *State)
TEXT ·call(SB), 0, $88-32
	MOVD args+8(FP), R0
	ADD  $8, RSP, R1
	COPY; COPY; COPY; COPY; COPY
	MOVD after+24(FP), R0
	STP  (R18_PLATFORM, g), 264(R0)
	MOVD R29, 280(R0)
	MOVD before+16(FP), R30
	MOVD 256(R30), R0
	AND  $0xf0000000, R0
	MSR  R0, NZCV
	ADD  $328, R30
	FILL(V0, V1, V2, V3)
	FILL(V4, V5, V6, V7)
	FILL(V8, V9, V10, V11)
	FILL(V12, V13, V14, V15)
	FILL(V16, V17, V18, V19)
	FILL(V20, V21, V22, V23)
	FILL(V24, V25, V26, V27)
	FILL(V28, V29, V30, V31)
	MOVD before+16(FP), R30
	LOAD(R0, R1, R2, R3)
	LOAD(R4, R5, R6, R7)
	LOAD(R8, R9, R10, R11)
	LOAD(R12, R13, R14, R15)
	LOAD(R16, R17, R20, R19)
	LOAD(R20, R21, R22, R23)
	LOAD(R24, R25, R26, R27)
	MOVD entry+0(FP), R30
	CALL (R30)
	MOVD after+24(FP), R30
	SAVE(R0, R1, R2, R3)
	SAVE(R4, R5, R6, R7)
	SAVE(R8, R9, R10, R11)
	SAVE(R12, R13, R14, R15)
	SAVE(R16, R17, R18_PLATFORM, R19)
	SAVE(R20, R21, R22, R23)
	SAVE(R24, R25, R26, R27)
	SAVE(g, R29, ZR, ZR)
	MRS  NZCV, R0
	MOVD R0, (R30)
	ADD  $72, R30
	KEEP(V0, V1, V2, V3)
	KEEP(V4, V5, V6, V7)
	KEEP(V8, V9, V10, V11)
	KEEP(V12, V13, V14, V15)
	KEEP(V16, V17, V18, V19)
	KEEP(V20, V21, V22, V23)
	KEEP(V24, V25, V26, V27)
	KEEP(V28, V29, V30, V31)
	ADD  $8, RSP, R0
	MOVD args+8(FP), R1
	COPY; COPY; COPY; COPY; COPY
	RET
