package main

import (
	"crypto/elliptic"
	"maps"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]P on P-521 with AVX2, by paired windows (chapter 4). K is k if that is below 2^520, and else n − k. Then
// K | 1 = Σ ±2^i over i < 520, the signs being the bits of (K >> 1) + 2^519. Ten signs make a digit D = 32a + b with a and
// b odd and at most 31 in size, and the top digit is positive. gen/windows521.go makes the 52 points [D]P, and
// gen/slope521.go adds them up by R ← 2^10·R + [D]P. R − P is taken if K is even, and the opposite if K is n − k.
//
// No addition meets equal or opposite points or the neutral element, for 0 < k < n and P of the prime order n. Take points
// as the integers that multiply P.
//   - The windows double 2^j for j < 9, and add ±u and ±v with 0 < v < u ≤ 992. So no factor of their scale is zero.
//   - In the chain R is 2^10·A for an odd A ≥ 1, |D| < 2^10 and 2^10·A + |D| < 2^520 < n, so R, R + D and R − D lie
//     strictly between 0 and n (p521Short_loop in the note's proofs, Scalar/WindowSchemes.lean). So do the values that are doubled.
//   - R − P has R = K | 1 between 1 and 2^520, which is not −1. R = 1 is K = 1, which is odd: the difference is not taken.
const windows521 = 52

func timesAVX2(f *file) {
	c, wide := newChain521(f), len(wideConstants)
	words := windowUnits(f, c)
	entry := func(at int) func() split { return func() split { return splitAt(byteAt(at, R12), words) } }
	x, twoY := entry(0), entry(entryBytes/2)
	c.writeProducts()
	c.writeEndings()
	c.writeDoubling()
	c.writeStart(x, twoY, entry((windows521+1)*entryBytes))
	c.writeAdd(x, twoY)
	c.writeResume()

	m := windows521v()
	entries, masks := m.place() // odd, then turned
	keeps := append([]GPPhysical{RDI, RAX}, kept...)
	saved := masks + 64
	frame := saved + 8*len(keeps)
	takesStack("fastp521avx2_times", frame+63+4*8) // alignment, and four return addresses
	f.begin("fastp521avx2_times", "TIMES on P-521: (X, Y, Z) of the scalar at SI times the point at DX to DI.")
	f.MOVQ(RSP, RAX)
	f.line("	.cfi_def_cfa_register %%rax")
	f.SUBQ(imm32(frame), RSP)
	f.ANDQ(I32(-64), RSP)
	for i, r := range keeps {
		f.MOVQ(r, local(saved+8*i))
	}
	at := saved + 8
	f.line("	.cfi_escape 0xf, 7, 0x77, %d, %d, %d, 6, 0x23, 8 /* the word at %d(%%rsp), plus 8 */", at&127|128, at>>7&127|128, at>>14, at)
	f.label("body")
	f.MOVQ(RSP, R12)
	f.LEAQ(byteAt(-scratchAt, R12), R14)
	signs521v(f, masks)
	f.label("point")
	point521v(f)
	f.label("windows")
	m.run(f, entries)
	f.label("chain")
	f.MOVQ(R12, RDI)
	f.LEAQ(byteAt(entries, R12), R12)
	f.MOVL(imm32(57), R14L)
	f.MOVL(imm32(mask29), R15L)
	f.CALL(unitAt("avx2chain521clear"))
	c.chain(entries, masks, local(saved))
	require(c.size <= entries, "the chain runs into the entries")
	f.label("leave")
	for i, r := range kept {
		fetch(f, local(saved+16+8*i), r)
	}
	fetch(f, local(at), RSP)
	f.line("	.cfi_def_cfa %%rsp, 8")
	f.RET()
	m.writeLoops(f)
	f.begin("avx2chain521clear", "Loads of high halves take in bytes behind an operand that nothing writes. They get a value, so that no",
		"register ever holds what the windows have left there.")
	f.VPXOR(X0, X0, X0)
	for _, name := range slices.Sorted(maps.Keys(c.place)) {
		if !strings.HasSuffix(name, asWords) {
			f.VMOVQ(X0, c.slot(name))
			f.VMOVQ(X0, c.slot(name).Offset(32))
		}
	}
	f.RET()
	f.begin("fastp521avx2_times_ahead", "Asks for the text above, in the order of use, and for its constants.")
	for _, ends := range [][2]string{{"fastp521avx2_times", f.unit}, {"avx2lanes521sqr", "fastp521avx2_times"}} {
		f.LEAQ(codeAt(unitAt(ends[0])), RAX)
		f.line("\tmovl $((L%s - L%s + 127) >> 7), %%r9d", ends[1], ends[0])
		f.CALL(unitAt("ask"))
	}
	f.LEAQ(NewDataAddr(NewStaticSymbol("Lwide"), 8*wide), RAX)
	f.MOVL(imm32((len(wideConstants)-wide)/16+1), R9L)
	f.JMP(unitAt("ask"))
}

// signs521v writes words whose top bits say that K is odd and that K is n − k, and the digits.
func signs521v(f *file, masks int) {
	const a, b, bits = 0, 96, 200 // in the scratch
	top := func(from Mem, bit, to int) {
		f.VPBROADCASTQ(from, Y0)
		f.VPSLLQ(imm8(63-bit), Y0, Y0)
		f.VMOVDQU(Y0, byteAt(to, R12))
	}
	f.note("n − k, and the choice")
	for i, w := range elliptic.P521().Params().N.Bits() {
		f.MOVQ(word(uint64(w)), RAX)
		map[bool]func(Op, Op){true: f.SUBQ, false: f.SBBQ}[i == 0](at(i, RSI), RAX)
		f.MOVQ(RAX, byteAt(b+8*i, R12))
	}
	top(at(8, RSI), 520-512, masks+32)
	for i := 0; i < 8; i += 4 {
		f.VBLENDVPD(Y0, byteAt(b+8*i, R12), loaded(f, at(i, RSI), Y1), Y1)
		f.VMOVDQU(Y1, byteAt(a+8*i, R12))
	}
	f.VMOVQ(at(8, RSI), X1)
	f.VMOVQ(byteAt(b+64, R12), X2)
	f.VBLENDVPD(X0, X2, X1, X1)
	f.VMOVQ(X1, byteAt(a+64, R12))
	clear32(f, RAX)
	top(byteAt(a, R12), 0, masks)
	f.note("(K >> 1) + 2^519, with zeros below")
	f.MOVQ(RAX, byteAt(bits-8, R12))
	for i := 0; i < 8; i += 4 {
		f.VPSRLQ(imm8(1), loaded(f, byteAt(a+8*i, R12), Y1), Y1)
		f.VPSLLQ(imm8(63), loaded(f, byteAt(a+8*i+8, R12), Y2), Y2)
		f.VPOR(Y1, Y2, Y1)
		f.VMOVDQU(Y1, byteAt(bits+8*i, R12))
	}
	f.VMOVQ(byteAt(a+64, R12), X1)
	f.VPSRLQ(imm8(1), X1, X1)
	f.VMOVQ(word(1<<7), X2)
	f.VPADDQ(X1, X2, X1)
	f.VMOVQ(X1, byteAt(bits+64, R12))

	f.note("eight windows in ten bytes, from the top. Five signs m stand for 2m − 31: entry m − 16, or 15 − m negated.")
	var gather, shifts, places [4]uint64
	for d, w := range []int{0, 1, 4, 5, 2, 3, 6, 7} { // as pick unpacks them
		bit := 70 - 10*w
		gather[d/2] |= uint64(0x80020100+bit/8*0x010101) << (d % 2 * 32)
		shifts[d/2] |= uint64(bit%8) << (d % 2 * 32)
	}
	for i, row := range oddIn {
		for l, m := range row {
			places[m/16] |= placeOf521(i, l) << (m / 2 % 8 * 8)
		}
	}
	places[2], places[3] = places[0], places[1]
	both := func(x uint64) Mem { return wideWords(slices.Repeat([]uint64{x<<32 | x}, 4)) }
	f.LEAQ(byteAt(bits+55, R12), RAX)
	f.LEAQ(byteAt(placesAt, R12), RCX)
	f.MOVL(imm32((rows521v+1)/2), R8L)
	f.VMOVDQU(wideWords(places[:]), Y5)
	f.label("digits")
	f.VBROADCASTI128(ptr(RAX), Y0)
	f.VPSHUFB(wideWords(gather[:]), Y0, Y0)
	f.VPSRLVD(wideWords(shifts[:]), Y0, Y0)
	for h, down := range []int{5, 0} {
		f.VPSRLD(imm8(down), Y0, Y1)
		f.VPAND(both(31), Y1, Y1)
		f.VPSLLD(imm8(27), Y1, Y2)
		f.VPSRAD(imm8(31), Y2, Y3)
		f.VPXOR(Y3, Y1, Y1)
		f.VPANDN(both(15), Y1, Y1)
		f.VPSLLD(imm8(24), Y1, Y3)
		f.VPOR(Y3, Y1, Y1)
		f.VPSHUFB(Y1, Y5, Y1)
		f.remark("the place in the lowest byte, and in the top one for its top bit")
		f.VMOVDQU(Y1, byteAt(64*h, RCX))
		f.VPXOR(both(1<<31|1), Y2, Y2)
		f.remark("not zero, with the sign of the digit")
		f.VMOVDQU(Y2, byteAt(64*h+32, RCX))
	}
	f.SUBQ(imm8(10), RAX)
	f.SUBQ(I32(-128), RCX)
	f.DECL(R8L)
	f.JNE(f.to("digits"))
}

func loaded(f *file, from Mem, r Op) Op {
	f.VMOVDQU(from, r)
	return r
}

// point521v cuts X, Y and Z, nine words of 58 bits each, into the lanes of the first quad.
func point521v(f *file) {
	for i := range 9 {
		f.VMOVQ(at(i, RDX), X0)
		f.VMOVQ(at(9+i, RDX), X1)
		f.VPUNPCKLQDQ(X1, X0, X0)
		f.VMOVQ(at(18+i, RDX), X1)
		f.VINSERTI128(imm8(1), X1, Y0, Y0)
		f.VMOVDQU(Y0, byteAt(32*i, R12))
	}
	for j := range planes521 {
		for half, r := range []Op{y(j), Y10} {
			k := j + half*planes521
			f.VPSLLQ(imm8(35-k%2*29), loaded(f, byteAt(k/2*32, R12), r), r)
			f.VPSRLQ(imm8(35-half*32), r, r)
		}
		f.VPBLENDD(imm8(0xaa), Y10, y(j), y(j))
	}
	carry521v(f)
	for j := range planes521 {
		f.VMOVDQU(y(j), byteAt(quadsOf+32*j, R12))
	}
}

// chain runs over the entries from R12 on, and writes the result.
func (c *chain521) chain(entries, masks int, result Mem) {
	f := c.f
	f.CALL(unitAt("avx2chain521start"))
	f.label("window")
	c.double10()
	f.label("doubled")
	f.ADDQ(imm32(entryBytes), R12)
	f.CALL(unitAt("avx2chain521add"))
	f.LEAQ(byteAt(entries+(windows521-1)*entryBytes, RDI), RAX)
	f.CMPQ(R12, RAX)
	f.JEQ(f.to("ends"))
	f.CALL(unitAt("avx2chain521resume"))
	f.JMP(f.to("window"))
	f.label("ends")
	lastZ := func() split {
		c.follows(slopeNextZ)
		c.mul("C", "Z")
		return c.carry(c.shifted(c.close(ending{}), 1), false)
	}
	f.note("R is kept, and −P is added")
	c.open()
	z := c.keep("Z of R", lastZ())
	z = c.carry(c.halve(z), false)
	c.set("Z", asSecond, z, 0)
	c.set("z", asSquared, z, 0)
	c.keep("Y1", c.keep("Y of R", c.value("Y0")))
	c.set("X1", asSecond, c.keep("X1", c.keep("X of R", c.value("X3"))), 0)
	c.end()
	f.ADDQ(imm32(entryBytes), R12)
	c.call("add")
	c.keep("Z", lastZ())
	c.end()
	f.label("result")
	fetch(f, result, R12)
	c.open()
	// choose takes b if the top bit at mask is set, in a time that is taken not to depend on it (chapter 13).
	choose := func(mask int, a, b split) (x split) {
		under := c.reg(vectorAt(byteAt(mask, RDI), 0))
		for k := range x {
			r := extents(a[k].r, func(l int, e extent) extent { return e.or(b[k].r[l]) })
			if k < 2 {
				x[k] = c.do("VBLENDVPD", r, under, b[k], c.reg(a[k]))
			} else {
				x[k] = c.toWord(c.do("VBLENDVPD", append(r, naught(3)...), under, c.toVector(b[k]), c.toVector(a[k])))
			}
		}
		return x
	}
	out := func(i int, x split) {
		x.box().within(upTo(1<<62-1, 1<<62-1, 1<<62-1, 1<<62-1))
		below, over := c.inOrder(x)
		for k, w := range []*datum{below, over, x[2]} {
			c.put(w, at(9*i+4*k, R12))
		}
	}
	out(0, choose(masks, c.value("X3"), c.value("X of R")))
	y := choose(masks, c.value("Y0"), c.value("Y of R"))
	out(1, choose(masks+32, y, c.less(aboveAll(either), y)))
	c.set("Z", asSecond, choose(masks, c.value("Z"), c.value("Z of R")), 0)
	c.follows(slopeEnd)
	c.mul("F", "Z")
	out(2, c.close(ending{}))
	c.follows("")
	c.end()
}
