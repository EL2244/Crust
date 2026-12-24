package main

import (
	"strings"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The inversion for AVX2 (chapter 7): the steps of inverse.go, beside an update on limbs of 30 bits. division30.go has
// the layout, and functions in Go with the same results.

// update30 names the registers of the update. own is a limb of (f, g, d, e) and swapped one of (g, f, e, d), diagonal
// is (u, r, u, r) and across (v, q, v, q), multiple is the j of update30Generic, and any gathers the limbs written, for the
// test of g = 0 in divide30. cursor starts at the division30, and steps so that field30 gives the limbs to be read.
var update30 = struct{ own, swapped, diagonal, across, multiple, carry, any VecPhysical }{Y0, Y1, Y2, Y3, Y4, Y5, Y6}

const limbs30, mask30 = 19, 1<<30 - 1

func field30(name string) Mem { return addr(at(cursor, division30).Field(name).Index(0).Index(0)) }

// enter30 opens a function whose first argument is a division30.
func enter30(name, doc string) {
	implement(name)
	Comment(strings.Split(doc, "\n")...)
	setFlags()
	fetch2(Param("s"), cursor)
	VMOVDQU(field30("matrix"), update30.diagonal)
	VMOVDQU(field30("matrix").Offset(32), update30.across)
}

// products30 multiplies the limbs at cursor by the matrix, and leaves the sums in own.
func products30() {
	r := update30
	VMOVDQU(field30("x"), r.own)
	VPSHUFD(U8(0x4e), r.own, r.swapped)
	acc(VPMULDQ, r.diagonal, r.own)
	acc(VPMULDQ, r.across, r.swapped)
	acc(VPADDQ, r.swapped, r.own)
}

// begin30 finds the multiple of m that clears the lowest limb, but for its upper bits.
func begin30() {
	r := update30
	products30()
	VPMULUDQ(field30("inv"), r.own, r.multiple)
	VMOVDQU(fourWords("2^32, the raise of a carry", 1<<32), r.carry)
	VPXOR(r.any.AsX(), r.any.AsX(), r.any.AsX())
}

// limb30 reads a limb and writes the one below, as a subroutine and among the steps. Sums are raised by 2^62, since AVX2
// shifts no signs in, and so carries by 2^32. As held, |u| + |v| and |q| + |r| are at most 2^30, so the two products
// add up to within ±2^60, and j·m in [0, 2^62) for j < 2^32.
func limb30() {
	r := update30
	products30()
	VPMULUDQ(field30("m"), r.multiple, r.swapped)
	acc(VPADDQ, fourWords("2^62 − 2^32", 1<<62-1<<32), r.swapped)
	acc(VPADDQ, r.swapped, r.own)
	acc(VPADDQ, r.own, r.carry)
	VPAND(fourWords("30 bits", mask30), r.carry, r.own)
	acc(VPSRLQ, U8(30), r.carry)
	VMOVDQU(r.own, field30("x").Offset(-32))
	VPOR(r.own, r.any, r.any)
	ADDQ(U8(32), cursor)
}

// end30 writes the last limb, which has the sign, and moves cursor back.
func end30() {
	r := update30
	acc(VPSUBQ, fourWords("2^32, the raise of a carry", 1<<32), r.carry)
	VMOVDQU(r.carry, field30("x").Offset(-32))
	VPOR(r.carry, r.any, r.any)
	SUBQ(U32(32*limbs30), cursor)
}

func updateUnit30() {
	r, least := update30, Y7
	subroutine("limb30", "The limb of (f, g, d, e) at 32(%s) is read. The one below is written at (%[1]s), left in %s and ORed into %s; %[1]s moves on.\n"+
		"%[4]s and %s have the matrix, %s the multiple of m and %s the carry. %s is overwritten.",
		cursor, r.own, r.any, r.diagonal, r.across, r.multiple, r.carry, r.swapped)
	limb30()
	RET()

	enter30("update30", "update30Generic of division30.go")
	begin30()
	VPBROADCASTQ(addr(Param("least")), least)
	VPAND(fourWords("lanes of d and e", 0, 0, 1<<64-1, 1<<64-1), least, least) // for d and e; m is zero in the other lanes
	acc(VPSUBQ, least, r.multiple)
	VPAND(fourWords("30 bits", mask30), r.multiple, r.multiple)
	acc(VPADDQ, least, r.multiple)
	MOVL(U32(limbs30), ECX)

	Label("limb")
	call("limb30")
	DECL(ECX)
	JNE(LabelRef("limb"))
	end30()
	VZEROUPPER()
	RET()
}

// divideUnit30 follows divide and group of inverse.go, in sixteen registers and with one group a pass. Three limbs are
// updated by calls before the steps, which need them, and the others beside the steps, two for three steps.
//
// The steps start from wordF = 2^6·f0 and wordG = 2^7·g0 + 2^62. They end with wordF = 2^6·f' + 2^37·v and
// wordG = 2^7·g' + 2^38·r, where 2^24·f' = u·f0 + v·g0 and 2^24·g' = q·f0 + r·g0. f' and g' lie within ±2^24, so rounding
// gives v and r, and u = (2^24·f' − v·g0)/f0, q alike. The entries lie within ±2^24. With fh and gh the bits above f0 and
// g0, the next f is f' + u·fh + v·gh ≡ f' + v·γ modulo 2^24. VPMULUDQ reads low halves, so what lies above does not count.
func divideUnit30() {
	if 3+2*groupSteps/3 != limbs30 {
		panic("a pass does not update all limbs")
	}
	r, passes := update30, R13
	window, g0, inv, t, u := Y7, Y8, Y9, Y10, Y11
	enter30("divide30", "divide30Generic of division30.go. A pass applies the matrix of the pass before to f, g, d and e in the lanes,\n"+
		"beside 24 steps in general registers on the low bits of the new f and g, which the pass before has worked out.\n"+
		"SI and DI are wordF and wordG, AX the counter, BX, CX and DX temporary, R9 is 1, R10 all ones, R11 counts turns, R12\n"+
		"is 2^6·γ, and R13 is 2·passes + public, since no register is left. R8 and Y0 to Y6 serve as in limb30.\n"+
		"f0 and g0 are the low 24 bits of f and g. Y7 has the bits above them, Y8 g0 and Y9 1/f0. _asm/avx2_inverse.go has\n"+
		"the forms of the words.")
	waiting := AllocLocal(8) // what the counter has beyond its byte
	MOVQ(U32(0), waiting)
	fetch2(Param("passes"), passes)
	fetch2(Param("public"), other)
	LEAQ(Mem{Base: other, Index: passes, Scale: 2}, passes) // public in the lowest bit, as in divide
	VMOVDQU(field30("x"), t.AsX())
	VMOVQ(t.AsX(), wordF)
	VPEXTRQ(U8(1), t.AsX(), wordG)
	SHLQ(U8(shiftF), wordF)
	SHLQ(U8(shiftG), wordG)
	words()
	MOVL(U32(128), counter.As32())
	MOVL(U32(1), one64.As32())
	MOVQ(I32(-1), ones)

	Label("pass")
	begin30()
	VPAND(fourWords("30 bits", mask30), r.multiple, r.multiple)
	Comment("The first call clears the lowest limb. The next two give the bits of the new f and g from 24 on, in Y7.")
	call("limb30")
	call("limb30")
	VPSRLQ(U8(groupSteps), r.own, window)
	call("limb30")
	VPSLLQ(U8(30-groupSteps), r.own, t)
	VPOR(t, window, window) // the bits above f0 and g0

	Comment("1/f0 modulo 2^5, then 2^10, 2^20 and 2^32")
	VMOVQ(wordF, t.AsX())
	VPBROADCASTQ(t.AsX(), t)
	acc(VPSRLQ, U8(shiftF), t)
	VPADDQ(t, t, inv)
	acc(VPADDQ, t, inv)
	two := g0
	VMOVDQU(fourWords("2", 2), two)
	VPXOR(two, inv, inv) // 3·f0 xor 2
	for range 3 {
		VPMULUDQ(t, inv, u)
		VPSUBQ(u, two, u)
		acc(VPMULUDQ, u, inv)
	}
	Comment("The bits above add v·γ to the next f0 and r·γ to the next g0, for γ = gh − fh·g0/f0.")
	VMOVQ(wordG, g0.AsX())
	VPBROADCASTQ(g0.AsX(), g0)
	acc(VPSRLQ, U8(shiftG), g0)
	VPMULUDQ(g0, inv, t)
	acc(VPMULUDQ, window, t)
	VPSHUFD(U8(0x4e), window, u)
	acc(VPSUBQ, t, u)
	acc(VPSLLQ, U8(shiftF), u)
	VMOVQ(u.AsX(), gamma)
	MOVL(U32(groupSteps/3), turns.As32())

	Label("steps")
	Comment("Three steps, as step in _asm/inverse.go explains, and two limbs. BZHI has a secret index, 0 or 128 (README.md, Secrets).")
	for i := range 3 {
		step(i)
		if i > 0 {
			limb30()
		}
	}
	Comment("DI and DX change places in each step.")
	MOVQ(halfG, wordG)
	DECL(turns.As32())
	JNE(LabelRef("steps"))
	end30()

	const top = marker - groupSteps // the lowest bit of r in wordG; that of v in wordF is one lower
	Comment("The words go to the lanes. v and r are rounded off their top bits, and the next words are made.")
	LEAQ(Mem{Base: wordF, Index: wordF, Scale: 1}, other) // shifted as wordG
	VMOVQ(other, t.AsX())
	VPINSRQ(U8(1), wordG, t.AsX(), t.AsX())
	VINSERTI128(U8(1), t.AsX(), t, t)
	MOVQ(U64(1<<(top-2)), other)
	entryV, entryR := odd, halfG
	LEAQ(Mem{Base: wordF, Index: other, Scale: 1}, entryV)
	LEAQ(Mem{Base: wordG, Index: other, Scale: 2}, entryR)
	SARQ(U8(top-1), entryV)
	SARQ(U8(top), entryR)
	IMULL(gamma.As32(), entryV.As32())
	IMULL(gamma.As32(), entryR.As32())
	ADDL(entryV.As32(), wordF.As32())
	LEAL(Mem{Base: wordG, Index: entryR, Scale: 2}, wordG.As32()) // gamma is shifted as wordF
	words()

	Comment("(v, r) lies on top, and (u, q) follows by a division modulo 2^32. Both are held times 64.")
	uq, vr := t, u
	VPADDQ(fourWords("rounds v and r", 1<<(top-1)), t, vr)
	VPSRAD(U8(top-32), vr, vr) // the shift with sign is on high halves, which then move down
	acc(VPSRLQ, U8(32), vr)
	acc(VPSRLQ, U8(shiftG), uq)
	acc(VPSLLQ, U8(groupSteps), uq)
	acc(VPMULUDQ, vr, g0)
	acc(VPSUBQ, g0, uq)
	acc(VPMULUDQ, inv, uq)
	VPSLLD(U8(30-groupSteps), uq, uq)
	VPSLLD(U8(30-groupSteps), vr, vr)
	VPBLENDD(U8(0xcc), vr, uq, r.diagonal)
	VPBLENDD(U8(0xcc), uq, vr, r.across)

	clamp(waiting)

	Comment("For a public number the loop ends once g = 0.")
	TESTL(U32(1), passes.As32())
	JEQ(LabelRef("secret"))
	VPEXTRQ(U8(1), r.any.AsX(), odd)
	TESTQ(odd, odd)
	JEQ(LabelRef("done"))

	Label("secret")
	SUBQ(U8(2), passes)
	CMPQ(passes, U8(2))
	JAE(LabelRef("pass"))

	Label("done")
	VMOVDQU(r.diagonal, field30("matrix"))
	VMOVDQU(r.across, field30("matrix").Offset(32))
	MOVQ(U32(0), waiting) // as in divide
	VZEROUPPER()
	RET()
}
