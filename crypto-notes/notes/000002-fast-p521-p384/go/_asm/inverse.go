package main

import (
	"fmt"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The inversion (chapter 7). division.go has the layout, the rule of the steps and both units in Go.

const (
	limbBits   = 48            // of f, g, d and e; also the steps of a pass
	groupSteps = limbBits / 2  // steps on one pair of words
	scale      = 52 - limbBits // limbs are shifted up by this, so that the halves of a product part at a limb
	limbCount  = 11
)

// Registers of the update, which begin, nextLimb and fillSign share. cursor points at the limb to be written.
var (
	cursor                 = R8
	own, swapped           = Y0, Y1 // a limb of (f, g, d, e), and of (g, f, e, d)
	along, across          = Y2, Y3 // the rows of division.matrix
	multiple, carry        = Y4, Y5 // multiple is the j of updateGeneric
	lowSum, highSum        = Y6, Y7
	zeros, mask52, inverse = Y8, Y9, Y10
)

// limbAt is the address of the limb k places above cursor in the field x or m of a division.
func limbAt(field string, k int) Mem {
	return addr(at(cursor, division).Field(field).Index(0).Index(0)).Offset(8 * lanes * k)
}

func matrixRow(i int) Mem { return addr(at(cursor, division).Field("matrix").Index(i).Index(0)) }

// enterDivision opens a function whose first argument is a division.
func enterDivision(name string) {
	implement(name)
	setFlags()
	Comment(fmt.Sprintf("%s points at a limb of s.x. %s and %s hold the rows of the matrix, %s holds 2^52 − 1, %s zero and %s s.inv.",
		cursor.Asm(), along.Asm(), across.Asm(), mask52.Asm(), zeros.Asm(), inverse.Asm()))
	fetch(Param("s"), cursor)
	broadcast(1<<52-1, mask52)
	acc(VPXORQ, zeros, zeros)
	VPBROADCASTQ(addr(at(cursor, division).Field("inv")), inverse)
	VMOVDQU64(matrixRow(0), along)
	VMOVDQU64(matrixRow(1), across)
}

// begin finds the multiple of m that clears the lowest limb, and the carry out of it. The lanes of f and g, where m is
// 0, are clear without it, except in the last update, of which only d is kept.
func begin() {
	subroutine("begin", "The multiple of m in %s and the carry in %s are made from the limb at %s, which is left in %s and, swapped, %s.\n"+
		"It reads the constants of its caller, and changes %s.", multiple, carry, cursor, own, swapped, lowSum)
	VMOVDQU64(limbAt("x", 0), own)
	VPSHUFD(U8(0x4e), own, swapped)
	acc(VPXORQ, lowSum, lowSum)
	VPMADD52LUQ(along, own, lowSum)
	VPMADD52LUQ(across, swapped, lowSum)
	acc(VPXORQ, multiple, multiple)
	VPMADD52LUQ(inverse, lowSum, multiple)
	acc(VPSRLQ, U8(scale), multiple)
	Comment("With the multiple of m the sum goes up to a multiple of 2^52.")
	VPADDQ(mask52, lowSum, carry)
	acc(VPSRLQ, U8(52), carry)
	RET()
}

// nextLimb writes one limb of the update, and calls between six times on the way.
func nextLimb(between func()) {
	between()
	acc(VPXORQ, highSum, highSum)
	VPMADD52HUQ(along, own, highSum)
	VPMADD52HUQ(across, swapped, highSum)
	between()
	VPADDQ(own, swapped, lowSum)
	VPSUBQ(lowSum, zeros, lowSum) // for the raise of the matrix
	VMOVDQU64(limbAt("x", 1), own)
	between()
	VPSHUFD(U8(0x4e), own, swapped)
	VPMADD52LUQ(along, own, lowSum)
	VPMADD52LUQ(across, swapped, lowSum)
	between()
	VPMADD52HUQ(limbAt("m", 0), multiple, highSum)
	VPMADD52LUQ(limbAt("m", 1), multiple, lowSum)
	acc(VPADDQ, carry, highSum)
	between()
	acc(VPSLLQ, U8(scale), highSum)
	acc(VPADDQ, highSum, lowSum)
	VPSRAQ(U8(52), lowSum, carry)
	between()
	acc(VPANDQ, mask52, lowSum)
	VMOVDQU64(lowSum, limbAt("x", 0))
	ADDQ(U8(8*lanes), cursor)
}

func limbAlone() {
	subroutine("limb", "The limb at %s is updated, and left in %s; %[1]s moves on.\n"+
		"%[3]s, %s and %s pass from begin or the limb before to the next, and %s changes. It reads %s and the caller's constants.",
		cursor, lowSum, own, swapped, carry, highSum, multiple)
	nextLimb(func() {})
	RET()
}

// fillSign writes the signs above the last limb, and moves cursor back.
func fillSign() {
	Comment("the limb of the signs")
	acc(VPSLLQ, U8(12), lowSum)
	acc(VPSRAQ, U8(63), lowSum)
	acc(VPSLLQ, U8(scale), lowSum)
	VMOVDQU64(lowSum, limbAt("x", 0))
	SUBQ(U32(8*lanes*limbCount), cursor)
}

func update() {
	least, mask := Y11, Y12
	enterDivision("update")
	call("begin")
	Comment("The multiple is brought into [least, least + 2^48).")
	VPBROADCASTQ(addr(Param("least")), least)
	VPSRLQ(U8(scale), mask52, mask)
	acc(VPSUBQ, least, multiple)
	acc(VPANDQ, mask, multiple)
	acc(VPADDQ, least, multiple)
	MOVL(U32(limbCount), ECX)

	Label("limb")
	call("limb")
	DECL(ECX)
	JNE(LabelRef("limb"))
	fillSign()
	VZEROUPPER()
	RET()
}

// Registers of the steps. A group works on the low 24 bits f0 and g0 of f and g. wordF holds 2^6·f and wordG 2^7·g, with
// a marker in bit 62, which comes out as the column (v, r) of the matrix in the top bits of both (chapter 7).
// The low byte of wordG is 128 if g is odd, so that BZHI takes it for a choice. That its time
// does not follow the index rests on timings (README.md, Secrets). SARX and ANDN shift and complement without a copy.
var (
	wordF, wordG, halfG   = RSI, RDI, RDX
	counter, other, odd   = RAX, RCX, RBX
	one64, ones           = R9, R10
	turns, gamma          = R11, R12
	window                = Y11           // the 24 bits above f0 and g0
	uq, vr, rest          = Y12, Y13, Y14 // the columns of the group's matrix, and (f, g) after it
	g0, inv, t, u         = Y16, Y17, Y18, Y19
	two, rounding, raised = Y20, Y21, Y22
)

const shiftF, shiftG, marker = 6, 7, 62

// step writes step i of the rule. The low byte of counter is 128 − c before the first step of three and 127 − c before
// the others, so one comparison with that of wordG tells whether g is odd and c ≥ 0, and g takes the place of f. Its
// complement stands for −c. In the second step the complement taken in the first is the right one: both steps can swap
// only for c = 0.
func step(i int) {
	g, half := wordG, halfG
	if i%2 == 1 {
		g, half = half, g
	}
	BZHIQ(g, wordF, odd) // f if g is odd, else 0
	SARXQ(one64, g, half)
	switch i % 3 {
	case 0:
		ANDNQ(ones, counter, other)
		CMPB(g.As8(), counter.As8())
		LEAQ(Mem{Base: counter, Disp: -1}, counter)
		CMOVQCC(half, wordF)
		CMOVQCC(other, counter)
		SUBQ(odd, half)
	case 1:
		CMPB(counter.As8(), g.As8())
		LEAQ(Mem{Base: counter, Disp: -1}, counter)
		CMOVQCS(half, wordF)
		CMOVQCS(other, counter)
		SUBQ(odd, half)
	case 2:
		ANDNQ(ones, counter, other)
		CMPB(counter.As8(), g.As8())
		CMOVQCS(half, wordF)
		CMOVQCS(other, counter)
		ADDQ(odd, half)
	}
}

// words cuts wordF and wordG to the bits of a group, and sets the marker.
func words() {
	ANDL(U32(1<<(groupSteps+shiftF)-1), wordF.As32())
	ANDL(U32(1<<(groupSteps+shiftG)-1), wordG.As32())
	BTSQ(U8(marker), wordG)
}

// group takes 24 steps, and updates four limbs beside them. The steps leave f' = (u·f0 + v·g0)/2^24 and
// g' = (q·f0 + r·g0)/2^24 below the markers v and r, so u and q follow by a division by f0. For the bits (fh, gh) above,
// the next words are f' + u·fh + v·gh and g' + q·fh + r·gh. Modulo 2^24, u is −v·g0/f0 and q is −r·g0/f0, so the next
// steps need not wait for them. Of the window only the low 24 bits count. Lanes hold (u, q, u, q), (v, r, v, r) and
// (f', g', f', g').
func group() {
	subroutine("group", "24 steps on %s, %s and %s, with the bits above in %s, give the columns %s and %s, (f, g) in %s and the next words.\n"+
		"Four limbs from %s on are updated as by limb. %s, %s, %s, %s and K1 have constants.\n"+
		"%s, %s, %s, %s, %s and %s to %s change.",
		wordF, wordG, counter, window, uq, vr, rest, cursor, one64, ones, two, rounding, odd, other, halfG, turns, gamma, g0, u)
	Comment("1/f0 modulo 2^5, then 2^10, 2^20 and 2^32")
	VPBROADCASTQ(wordF, t)
	acc(VPSRLQ, U8(shiftF), t)
	VPADDQ(t, t, inv)
	acc(VPADDQ, t, inv)
	acc(VPXORQ, two, inv)
	for range 3 {
		VPMULUDQ(t, inv, u)
		VPSUBQ(u, two, u)
		acc(VPMULUDQ, u, inv)
	}
	Comment("The bits above add v·γ to the next f0 and r·γ to the next g0, for γ = gh − fh·g0/f0.")
	VPBROADCASTQ(wordG, g0)
	acc(VPSRLQ, U8(shiftG), g0)
	VPMULUDQ(g0, inv, t)
	acc(VPMULUDQ, window, t)
	VPSHUFD(U8(0x4e), window, u)
	acc(VPSUBQ, t, u)
	acc(VPSLLQ, U8(shiftF), u)
	VMOVQ(u.AsX(), gamma)
	MOVL(U32(groupSteps/6), turns.As32())

	Label("steps")
	Comment("A turn runs six steps in general registers and updates one limb. DI and DX alternate as g and g/2.",
		"BZHI gives f if g is odd, else 0. Its index is secret (README.md, Secrets).")
	i := 0
	nextLimb(func() { step(i); i++ })
	DECL(turns.As32())
	JNE(LabelRef("steps"))

	const top = marker - groupSteps // the lowest bit of r in wordG; that of v in wordF is one lower
	Comment("The words go to the lanes. v and r are read from their top bits, rounded, and the next words are made.")
	LEAQ(Mem{Base: wordF, Index: wordF, Scale: 1}, other)
	VPBROADCASTQ(other, rest)
	VPBROADCASTQ(wordG, K1, rest)
	v, r := odd, halfG
	MOVQ(U64(1<<(top-2)), other)
	LEAQ(Mem{Base: wordF, Index: other, Scale: 1}, v)
	LEAQ(Mem{Base: wordG, Index: other, Scale: 2}, r)
	SARQ(U8(top-1), v)
	SARQ(U8(top), r)
	IMULL(gamma.As32(), v.As32())
	IMULL(gamma.As32(), r.As32())
	ADDL(v.As32(), wordF.As32())
	LEAL(Mem{Base: wordG, Index: r, Scale: 2}, wordG.As32())
	words()

	Comment("(v, r) and (f, g) are split. (u, q) = (2^24·(f, g) − (v, r)·g0)/f0 follows by a division modulo 2^32.")
	VPADDQ(rounding, rest, vr)
	acc(VPSRAQ, U8(top), vr)
	acc(VPSLLQ, U8(64-top), rest)
	acc(VPSRAQ, U8(64-top+shiftG), rest)
	VPSLLQ(U8(groupSteps), rest, uq)
	VPMULUDQ(vr, g0, t)
	acc(VPSUBQ, t, uq)
	acc(VPMULUDQ, inv, uq)
	acc(VPSLLQ, U8(32), uq)
	acc(VPSRAQ, U8(32), uq)
	RET()
}

// divide carries the words from pass to pass: the second group makes the low 24 bits of f and g after the update to come.
func divide() {
	passes, uq0, vr0 := R13, Y23, Y24
	enterDivision("divide")
	waiting := AllocLocal(8) // what the counter has beyond its byte
	MOVQ(U32(0), waiting)
	fetch(Param("passes"), passes)
	fetch(Param("public"), other)
	LEAQ(Mem{Base: other, Index: passes, Scale: 2}, passes) // public in the lowest bit: no register is left for it
	broadcast(2, two)
	broadcast(1<<(marker-groupSteps-1), rounding)
	broadcast(1<<limbBits, raised)
	maskSet{lane1 | lane3}.set()
	Comment("The words of the first group, for which the matrix is the identity, and c = 0")
	VMOVDQU64(limbAt("x", 0), t.AsX())
	VMOVQ(t.AsX(), wordF)
	VPEXTRQ(U8(1), t.AsX(), wordG)
	SHLL(U8(shiftF-scale), wordF.As32())
	SHLL(U8(shiftG-scale), wordG.As32())
	words()
	MOVL(U32(128), counter.As32())
	MOVL(U32(1), one64.As32())
	MOVQ(I32(-1), ones)

	Label("pass")
	Comment("The eleven limbs are updated by the last matrix (1, 4 in group, 2, 4 in group) while the steps make the next.")
	call("begin")
	call("limb")
	VPSRLQ(U8(scale+groupSteps), lowSum, window)
	call("group")

	Comment("The window of the second group: the matrix of the first on bits 24 to 71 of f and g,",
		"from limbs 0 and 1. Low halves of products are right for negative factors too.")
	VPSRLQ(U8(scale+groupSteps), limbAt("x", -5), t)
	VPSLLQ(U8(groupSteps-scale), limbAt("x", -4), u)
	acc(VPORQ, u, t)
	VPERMQ(U8(0x00), t, u)
	VPMADD52LUQ(u, uq, rest)
	VPERMQ(U8(0x55), t, u)
	VPMADD52LUQ(u, vr, rest)
	VPSRLQ(U8(groupSteps), rest, window)
	VMOVDQA64(uq, uq0)
	VMOVDQA64(vr, vr0)
	call("limb")
	call("limb")
	call("group")
	fillSign()

	clamp(waiting)

	Comment("The product of the two matrices, raised by 2^48")
	for _, p := range [][3]VecPhysical{{along, uq0, vr0}, {across, vr0, uq0}} {
		VPUNPCKLQDQ(p[2], p[1], t)
		VPUNPCKHQDQ(p[2], p[1], u)
		acc(VPMULDQ, uq, t)
		acc(VPMULDQ, vr, u)
		VPADDQ(t, u, p[0])
		acc(VPADDQ, raised, p[0])
	}
	Comment("R13 has twice the passes left, this one counted, plus public. A public value ends early, at g = 0.")
	TESTL(U32(1), passes.As32())
	JEQ(LabelRef("secret"))
	VMOVDQU64(limbAt("x", 0), t.AsX())
	for k := 1; k < limbCount; k++ {
		acc(VPORQ, limbAt("x", k), t.AsX())
	}
	VPEXTRQ(U8(1), t.AsX(), odd)
	TESTQ(odd, odd)
	JEQ(LabelRef("done"))

	Label("secret")
	SUBQ(U8(2), passes)
	CMPQ(passes, U8(2))
	JAE(LabelRef("pass"))

	Label("done")
	VMOVDQU64(along, matrixRow(0))
	VMOVDQU64(across, matrixRow(1))
	MOVQ(U32(0), waiting) // secret: cleared now, before erasing clears the stack
	VZEROUPPER()
	RET()
}

// clamp keeps what the counter has beyond its byte in waiting. The byte 128 − c, complemented if c ≤ 0, is 128 − c or
// 127 + c, which falls as |c| grows. What it would fall below 64 waits, and a swap does not change that.
func clamp(waiting Mem) {
	Comment("The byte of the counter is brought into [64, 191]. Beyond that only the sign of c counts in a pass,",
		"since a pass moves c by at most 32 or changes its sign. The rest of |c| waits on the stack.")
	MOVBQSX(counter.As8(), counter)
	MOVQ(counter, other)
	SARQ(U8(63), other)
	XORQ(other, counter)
	ADDQ(waiting, counter)
	MOVQ(counter, odd)
	MOVL(U32(64), halfG.As32())
	CMPQ(counter, halfG)
	CMOVQLT(halfG, counter)
	SUBQ(counter, odd)
	MOVQ(odd, waiting)
	XORQ(other, counter)
}
