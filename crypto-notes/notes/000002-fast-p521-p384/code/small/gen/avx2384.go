package main

import (
	"math/big"
	"slices"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// P-384 has 16 limbs of 24 bits. With x = 2^24, x^16 ≡ 1 + x^4 + 2^8·(x^5 − x). The ranges leave room for
// the carries of carry384v and fold384v.
var avx2384 = avx2Field{name: "avx2384", form: "An element has 16 limbs of 24 bits.", planes: planes384, last: 1,
	fresh: interval{-1 << 10, unit384}, loose: interval{-unit384, unit384},
	set: set384v, get: get384v, product: product384v, carry: carry384v}

const planes384, mask24, unit384 = 8, 1<<24 - 1, 1<<24 + 1<<18

// Each limb of the fold starts from columnStart, so high that (limb >> 8) + h[j − 5] − h[j − 1] in fold384v is not
// negative. The high columns 11 to 14 start from cutStart where they are cut.
const columnStart, cutStart = 3 << 62, 1 << 53

// limbs24 cuts x into 16 limbs, the last of any size.
func limbs24(x *big.Int) (l [16]uint64) {
	for k := range l {
		l[k] = new(big.Int).Rsh(x, uint(24*k)).Uint64()
		if k < 15 {
			l[k] &= mask24
		}
	}
	return l
}

// set384v masks limb k out of the 16 bytes from 3k on, which lie within the slot of the number.
func set384v(v avx2Field, f *file) {
	f.VPBROADCASTQ(word(mask24), Y1)
	for k := range 16 {
		f.VPAND(byteAt(3*k, RSI), X1, X0)
		f.VMOVD(X0, v.limbAt(RDI, k))
	}
	f.RET()
}

// get384v adds up the limbs of x + 2p, writing bytes as they are finished, and reduces from below 4p. Each limb of 2p
// borrows 2 from the next, so that no sum is negative.
func get384v(v avx2Field, f *file) {
	sum, limb, twoP := X0, X1, X2
	f.VPXOR(sum, sum, sum)
	f.VMOVDQU(Y0, byteAt(40, RDI))
	f.remark("clears bytes 40 to 71")
	f.note("limbs plus those of 2p, so that none is negative; each store but the last is overwritten above its finished bytes")
	number := between(0, 0)
	for k, bias := range limbs24(new(big.Int).Lsh(p384, 1)) {
		if k < 15 {
			bias += 2 << 24
		}
		if k > 0 {
			bias -= 2
		}
		number = number.plus(v.biased(k, bias).up(24 * k))
		f.VMOVD(v.limbAt(RSI, k), limb)
		f.VMOVQ(word(bias), twoP)
		f.VPADDD(twoP, limb, limb)
		f.VPADDQ(limb, sum, sum)
		f.VMOVQ(sum, byteAt(3*k, RDI))
		f.VPSRLQ(imm8(24), sum, sum)
	}
	require(number.hi.Cmp(new(big.Int).Lsh(p384, 2)) < 0, "an element may reach 4p")
	f.note("below 4p: each reduce subtracts p, the first slot, if it can, and keeps DI, SI, DX and R8")
	f.MOVQ(RDI, RSI)
	f.MOVQ(R14, RDX)
	f.CALL(unitAt("reduce"))
	f.CALL(unitAt("reduce"))
	f.JMP(unitAt("reduce"))
}

// carry384v carries each limb into the next. The carries of plane 7 change halves: limb 7 carries into limb 8, and limb
// 15 into limbs 0, 1, 4 and 5.
func carry384v(f *file) {
	masks, top, shifted, in, out := Y15, Y12, Y13, Y10, Y11
	f.note("first the carries of limb 7, to 8, and of 15, to 0, in %s; that of 15 also to 4 in %s, and times 2^8 to 5 and off 1 in %s",
		in.Asm(), top.Asm(), shifted.Asm())
	f.VPBROADCASTQ(word(mask24<<32|mask24), masks)
	f.VPSRAD(imm8(24), Y7, in)
	f.VPSRLQ(imm8(32), in, top)
	f.VPSLLD(imm8(8), top, shifted)
	f.VPSHUFD(U8(swapHalves), in, in)
	f.VPAND(masks, Y7, Y7)
	for j := range planes384 - 1 {
		f.VPSRAD(imm8(24), y(j), out)
		f.VPAND(masks, y(j), y(j))
		f.VPADDD(in, y(j), y(j))
		in, out = out, in
	}
	f.VPADDD(in, Y7, Y7)
	f.VPADDD(top, Y4, Y4)
	f.VPADDD(shifted, Y5, Y5)
	f.VPSUBD(shifted, Y1, Y1)
}

// The scratch of a product, in vectors:
//
//	 0 to  7   b0, then P of the second part, then h[0] to h[7]
//	 8 to 15   b1, then middle(0) to middle(3) and P of the third part
//	16 to 23   b0 − b1
//	24 to 31   c[0] to c[7]
//	32 to 39   the upper half of a0·b0, then v[0] to v[7], the last four then middle(4) to middle(7)
//	40 to 46   P of the first part, then h[8] to h[14]
//
// middle(4) to middle(7) may replace v[4] to v[7] since part384v stores its columns 12 to 15, which read these, first.
func lowColumn(k int) spot { // of a0·b0, k < 15
	if k < 8 {
		return scratchSpot(24+k, "c[%d]", k)
	}
	return scratchSpot(24+k, "(a0·b0)[%d]", k)
}
func shared(k int) spot { return scratchSpot(32+k, "v[%d]", k) } // (a0·b0)[8 + k] + (a1·b1)[k], k < 8
func middle(k int) spot { // c[8 + k], k < 8
	if k < 4 {
		return scratchSpot(8+k, "c[%d]", 8+k)
	}
	return scratchSpot(32+k, "c[%d]", 8+k)
}
func highColumn(j int) spot { // h[j] = c[16 + j], j < 15
	if j < 8 {
		return scratchSpot(j, "h[%d]", j)
	}
	return scratchSpot(32+j, "h[%d]", j)
}

func factorB(i int) spot {
	return scratchSpot(i, "%s[%d]", []string{"b0", "b1", "(b0 − b1)"}[i/8], i%8)
}

func plus64(f *file, x, sum Op) { f.VPADDQ(x, sum, sum) }

// product384v cuts the product twice by Karatsuba's method: with a = a0 + x^8·a1 and b alike, the middle part is
// (a1 − a0)·(b0 − b1) + a0·b0 + a1·b1. It then folds the high columns and carries in one step (chapter 10).
func product384v(f *file) {
	factors(f, RDX, planes384, 0)
	f.timed("avx2384product", registersFrom(0, planes384), func() { times384v(f) })
}

// times384v multiplies the planes at SI by those from Y0 on.
func times384v(f *file) {
	f.note("b0, b1 and b0 − b1 in the low halves, which VPMULDQ reads")
	for j := range planes384 {
		f.VPSRLQ(imm8(32), y(j), Y8)
		f.VPSUBD(Y8, y(j), Y9)
		for i, r := range []Op{y(j), Y8, Y9} {
			factorB(8*i+j).store(f, r)
		}
	}
	a0 := func(j int, r Op) { halfWord{plane(RSI, j), false}.load(f, r, "a0[%d]", j) }
	a1 := func(j int, r Op) { halfWord{plane(RSI, j), true}.load(f, r, "a1[%d]", j) }
	f.note("a0·b0")
	part384v(f, a0, 0, 40, func(k int) (spot, []spot) { return lowColumn(k), nil })
	f.note("a1·b1, on the upper half of a0·b0: v[k] = (a0·b0)[8 + k] + (a1·b1)[k]; h[j] is column 16 + j")
	part384v(f, a1, 8, 0, func(k int) (spot, []spot) {
		if k < 7 {
			return shared(k), []spot{lowColumn(8 + k)}
		}
		if k == 7 {
			return shared(7), nil
		}
		return highColumn(k), nil
	})
	a1LessA0 := func(j int, r Op) {
		a1(j, r)
		f.VPSUBD(plane(RSI, j), r, r)
		f.remark("less a0[%d]", j)
	}
	f.note("D = (a1 − a0)·(b0 − b1): c[8 + k] = D[k] + v[k] + c[k], and h[k] = D[8 + k] + v[k] + h[8 + k]")
	part384v(f, a1LessA0, 16, 12, func(k int) (spot, []spot) {
		if k < 8 {
			return middle(k), []spot{shared(k), lowColumn(k)}
		}
		if k == 15 {
			return highColumn(7), []spot{shared(7)}
		}
		return highColumn(k - 8), []spot{shared(k - 8), highColumn(k)}
	})
	f.note("h[11] to h[14] come back into h[0] to h[4]; the constant keeps them positive where they are cut")
	reenter384v(f)
	f.note("the fold: limb j = c[j] + h[j] + h[j − 4] + 2^8·(h[j − 5] − h[j − 1]) + a start; the starts add up to a multiple of p")
	fold384v(f)
}

// part384v multiplies the eight limbs that a loads by those from vector b of the scratch on, in three blocks of four by
// four: P of the lower halves, R of the upper halves and M of the differences. With S[j] = P[4 + j] + R[j], the columns
// are P[j], S[j] + P[j] + M[j], S[j] + R[4 + j] + M[4 + j] and R[4 + j]. Column k is stored at to, with more added.
// P[j] waits at the vectors from kept on.
func part384v(f *file, a func(j int, r Op), b, kept int, where func(k int) (to spot, more []spot)) {
	limb, t := Y4, Y5
	waiting := func(j int) spot { return scratchSpot(kept+j, "P[%d]", j) }
	// block adds the products of Y0 to Y3 and the limbs that load brings to the seven sums, and starts those in unset.
	block := func(sums []Op, unset int, load func(i int)) {
		for i := range 4 {
			load(i)
			for j := range 4 {
				if has(unset, i+j) {
					f.VPMULDQ(limb, y(j), sums[i+j])
					unset &^= 1 << (i + j)
					continue
				}
				f.VPMULDQ(limb, y(j), t)
				plus64(f, t, sums[i+j])
			}
		}
	}
	put := func(k int, sum Op) {
		to, more := where(k)
		for _, x := range more {
			x.add(f, sum, t)
			sum = t
		}
		to.store(f, sum)
	}
	low, s := []Op{Y6, Y7, Y8, Y9}, []Op{Y10, Y11, Y12, Y13}
	f.note("P, of the lower halves: P[0..3] in %s, P[4..6] in %s", named(low), named(s[:3]))
	for j := range 4 {
		a(j, y(j))
	}
	block(slices.Concat(low, s[:3]), 0b1111111, func(i int) { factorB(b+i).load(f, limb) })
	for j := range 4 {
		waiting(j).store(f, low[j])
		put(j, low[j])
		a(4+j, y(j))
	}
	high := low[:3]
	f.note("R, of the upper halves: S[j] = P[4 + j] + R[j] in %s, R[4..6] in %s", named(s), named(high))
	block(slices.Concat(s, high), 0b1111000, func(i int) { factorB(b+4+i).load(f, limb) })
	if to, more := where(15); more != nil { // the product itself has fifteen columns
		more[0].load(f, t)
		to.store(f, t)
	}
	for j := range 3 {
		put(12+j, high[j])
		plus64(f, s[j], high[j])
	}
	put(11, s[3])
	f.note("M, of the differences: onto S[j] + P[j] in %s and S[j] + R[4 + j] in %s", named(s), named(high))
	for j := range 4 {
		waiting(j).add(f, s[j], s[j])
		a(j, t)
		f.VPSUBD(t, y(j), y(j))
	}
	block(slices.Concat(s, high), 0, func(i int) {
		factorB(b+i).load(f, limb)
		f.VPSUBD(factorB(b+4+i).Mem, limb, limb)
		f.remark("less %s", factorB(b+4+i).name)
	})
	for j := range 4 {
		put(4+j, s[j])
	}
	for j := range 3 {
		put(8+j, high[j])
	}
}

// reenter384v adds to h[0] to h[4] what the fold of h[11] to h[14] would put above column 15: h[12 + j] and
// 2^8·h[11 + j], which is cut at bit 24.
func reenter384v(f *file) {
	sum, cut, low := Y0, Y1, Y2
	for j := range 5 {
		highColumn(j).load(f, sum)
		if j < 3 {
			highColumn(12+j).add(f, sum, sum)
		}
		if j > 0 {
			plus64(f, cut, sum)
		}
		if j < 4 {
			f.VPBROADCASTQ(word(cutStart), cut)
			highColumn(11+j).add(f, cut, cut)
			f.VPSLLQ(imm8(48), cut, low)
			f.VPSRLQ(imm8(40), low, low)
			f.VPSRLQ(imm8(16), cut, cut)
			plus64(f, low, sum)
		}
		highColumn(j).store(f, sum)
	}
}

// starts384v has what is added to columnStart for each limb, so that all starts add up to a multiple of p.
func starts384v() [16]uint64 {
	sum := new(big.Int)
	for k := range 16 {
		sum.Add(sum, new(big.Int).Lsh(new(big.Int).SetUint64(columnStart), uint(24*k)))
	}
	for j := range 4 {
		sum.Add(sum, new(big.Int).Lsh(big.NewInt(cutStart<<8), uint(24*(16+j))))
	}
	return limbs24(sum.Mod(sum.Neg(sum), p384))
}

// fold384v turns the columns into planes, in two chains of carries. The last two limbs of each half carry first, each
// half into the other, so that only small carries are left at the ends. These four limbs do not read h[0], which
// takes the carry of limb 15.
func fold384v(f *file) {
	toLow, toHigh, high, masks := Y9, Y10, Y14, Y15
	starts := starts384v()
	// limb makes c[j] + h[j] + h[j − 4] + 2^8·(h[j − 5] − h[j − 1]) + carry in register r, right in its low 24 bits, and the
	// bits above these in carry. The sum itself would not fit a word.
	limb := func(j int, r, carry Op, begins bool) {
		d, shifted := Y12, Y13
		f.note("limb %d in %s, its carry in %s", j, r.Asm(), carry.Asm())
		f.VPBROADCASTQ(word(columnStart+starts[j]), r)
		if j < 8 {
			lowColumn(j).add(f, r, r)
		} else {
			middle(j-8).add(f, r, r)
		}
		for _, i := range []int{j, j - 4} {
			if 0 <= i && i < 15 {
				highColumn(i).add(f, r, r)
			}
		}
		if !begins {
			plus64(f, carry, r)
		}
		f.VPSRLQ(imm8(8), r, carry)
		if j > 0 {
			if j >= 5 {
				highColumn(j-5).load(f, d)
			} else {
				f.VPXOR(d.AsX(), d.AsX(), d.AsX())
			}
			f.VPSUBQ(highColumn(j-1).Mem, d, d)
			f.remark("less %s", highColumn(j-1).name)
			f.VPSLLQ(imm8(8), d, shifted)
			plus64(f, d, carry)
			plus64(f, shifted, r)
		}
		f.VPSRLQ(imm8(16), carry, carry)
	}
	finish := func(j int) {
		packHalves(f, high, y(j))
		f.VPAND(masks, y(j), y(j))
	}
	f.VPBROADCASTQ(word(mask24<<32|mask24), masks)
	limb(6, Y6, toLow, true)
	limb(14, Y8, toHigh, true)
	limb(7, Y7, toLow, false)
	limb(15, high, toHigh, false)
	finish(7)
	f.note("the carry of limb 15 weighs x^16 and joins h[0]; that of limb 7 begins the chain of limbs 8 to 13")
	highColumn(0).add(f, toHigh, toHigh)
	highColumn(0).store(f, toHigh)
	f.VMOVDQU(toLow, toHigh)
	for j := range 6 {
		limb(j, y(j), toLow, j == 0)
		limb(8+j, high, toHigh, false)
		finish(j)
	}
	f.note("the chains end in limbs 6 (Y6) and 14 (Y8), which carry into 7 and 15 (Y7)")
	keepLow(f, 24, Y6)
	keepLow(f, 24, Y8)
	f.VPADDQ(toLow, Y6, Y6)
	f.VPADDQ(toHigh, Y8, high)
	f.VPSRLQ(imm8(24), Y6, toLow)
	f.VPSRLQ(imm8(24), high, toHigh)
	f.VPSLLQ(imm8(32), toHigh, toHigh)
	f.VPADDD(toLow, Y7, Y7)
	f.VPADDD(toHigh, Y7, Y7)
	finish(6)
}

// A halfWord names the low or the high halves of the four words at an address.
type halfWord struct {
	at   Op
	high bool
}

// load brings them to the low halves of register r, which are what VPMULDQ reads. VMOVSHDUP loads and moves them in
// one instruction; it does no arithmetic.
func (h halfWord) load(f *file, r Op, name string, args ...any) {
	if h.high {
		f.VMOVSHDUP(h.at, r)
	} else {
		f.VMOVDQU(h.at, r)
	}
	f.remark(name, args...)
}
