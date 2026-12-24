//go:build !purego

#include "textflag.h"

// A group of four entries lies limb by limb, so two registers hold one limb of a group, and VTBL copies the wanted words
// from them, for two digits at a time. It gives zero where an index byte is 32 or more, as in all groups but the wanted
// one (chapter 5). The indices are secret, and TBL is on Arm's list for DIT.

// V20 has the four indices, digit >> 1, in 16 bits each, and V21 the bytes 0 to 7 twice. group comes in with the places of
// two indices' low bytes, one for each half. It leaves with index / 4 in all bytes of the half, and bytes with the
// places of the entry's eight bytes in a limb of its group, 8·(index mod 4) + 0 to 7.
#define SPLIT(group, bytes) \
	VTBL  group.B16, [V20.B16], group.B16 \
	VSHL  $6, group.B16, bytes.B16        \
	VUSHR $3, bytes.B16, bytes.B16        \
	VORR  V21.B16, bytes.B16, bytes.B16   \
	VUSHR $2, group.B16, group.B16

// index is bytes where group has come down to zero, and all ones elsewhere. In 64 groups it does so once at most.
#define NEXT(group, bytes, index) \
	VCMTST group.B16, group.B16, index.B16 \
	VORR   bytes.B16, index.B16, index.B16 \
	VSUB   V28.B16, group.B16, group.B16

// One limb, in low and high, for digits 0 and 1 (first) and for 2 and 3 (second).
#define PICK(low, high, first, second) \
	VTBL V30.B16, [low.B16, high.B16], V22.B16 \
	VTBL V31.B16, [low.B16, high.B16], V23.B16 \
	VORR V22.B16, first.B16, first.B16         \
	VORR V23.B16, second.B16, second.B16

// Three limbs of one element. ST1 of one lane is not in our extract of that list; it rests on timings (README.md, Secrets).
#define STORE(a, b, c, lane) \
	VST1.P a.D[lane], 8(R0) \
	VST1.P b.D[lane], 8(R0) \
	VST1   c.D[lane], (R0)  \
	ADD    R5, R0

// func scanThree(z, t *uint64, limbs, groups int, digits *[4]uint16)
TEXT ·scanThree(SB), NOSPLIT, $0-40
	LDP   z+0(FP), (R0, R1)
	LDP   limbs+16(FP), (R2, R3)
	MOVD  digits+32(FP), R4
	LSL   $3, R2, R5
	SUB   $16, R5, R5 // bytes from the third limb to the next element
	LSL   $5, R2, R6
	SUB   $64, R6, R6 // bytes from the third limb to the next group
	VLD1  (R4), [V20.H4]
	VUSHR $1, V20.H4, V20.H4
	VMOVQ $0x0706050403020100, $0x0706050403020100, V21
	// the places of the low bytes of indices 0 and 1, and of 2 and 3
	VMOVQ $0, $0x0202020202020202, V24
	VMOVQ $0x0404040404040404, $0x0606060606060606, V25
	SPLIT(V24, V26)
	SPLIT(V25, V27)
	VMOVI $1, V28.B16
	VEOR  V0.B16, V0.B16, V0.B16
	VEOR  V1.B16, V1.B16, V1.B16
	VEOR  V2.B16, V2.B16, V2.B16
	VEOR  V3.B16, V3.B16, V3.B16
	VEOR  V4.B16, V4.B16, V4.B16
	VEOR  V5.B16, V5.B16, V5.B16

	// Every group is read. V16 to V21 take its three limbs. V0 to V2 collect them for digits 0 and 1, V3 to V5 for 2 and 3.
group:
	VLD1.P 64(R1), [V16.D2, V17.D2, V18.D2, V19.D2]
	VLD1   (R1), [V20.D2, V21.D2]
	ADD    R6, R1
	NEXT(V24, V26, V30)
	NEXT(V25, V27, V31)
	PICK(V16, V17, V0, V3)
	PICK(V18, V19, V1, V4)
	PICK(V20, V21, V2, V5)
	SUB    $1, R3
	CBNZ   R3, group

	STORE(V0, V1, V2, 0)
	STORE(V0, V1, V2, 1)
	STORE(V3, V4, V5, 0)
	STORE(V3, V4, V5, 1)
	RET

#define VECTORS(a, b, c, d) VMOVI $0, a.B16; VMOVI $0, b.B16; VMOVI $0, c.B16; VMOVI $0, d.B16
#define WORDS(a, b, c) MOVD ZR, a; MOVD ZR, b; MOVD ZR, c

// A write to a vector register also zeroes the bits that SVE has above 128. The units' predicate P0 is a constant.
//
// func zeroRegistersArm()
TEXT ·zeroRegistersArm(SB), NOSPLIT, $0-0
	VECTORS(V0, V1, V2, V3)
	VECTORS(V4, V5, V6, V7)
	VECTORS(V8, V9, V10, V11)
	VECTORS(V12, V13, V14, V15)
	VECTORS(V16, V17, V18, V19)
	VECTORS(V20, V21, V22, V23)
	VECTORS(V24, V25, V26, V27)
	VECTORS(V28, V29, V30, V31)
	WORDS(R0, R1, R2)
	WORDS(R3, R4, R5)
	WORDS(R6, R7, R8)
	WORDS(R9, R10, R11)
	WORDS(R12, R13, R14)
	WORDS(R15, R16, R17)
	WORDS(R19, R20, R21)
	WORDS(R22, R23, R24)
	WORDS(R25, R26, R27)
	CMP R0, R0 // the flags
	RET

// Programs cannot read MIDR_EL1 themselves. Linux answers the trap where it reports HWCAP_CPUID.
//
// func implementer() uint64
TEXT ·implementer(SB), NOSPLIT, $0-8
	MRS  MIDR_EL1, R0
	UBFX $24, R0, $8, R0
	MOVD R0, ret+0(FP)
	RET
