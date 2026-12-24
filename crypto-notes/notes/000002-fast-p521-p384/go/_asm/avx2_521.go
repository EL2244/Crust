package main

import (
	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

const mask26, mask27 = 1<<26 - 1, 1<<27 - 1

// As 2^520 = 1/2, the columns of 2ab are the Toeplitz matrix with the diagonals d(l) = 2b[l] for l ≥ 0 and b[20 + l]
// below, times the vector a. This is cut twice (chapter 10). A cut splits the matrix into the blocks T(0) on its
// diagonal, T(−) above and T(+) below, and the vector into halves v0 and v1. With s = T(0)·(v0 + v1), the low rows
// are s + (T(−) − T(0))·v1 and the high rows s + (T(+) − T(0))·v0.
var pairs521 = pairs{name: "Pairs521", planes: 10, spread: spread521, product: product521, carry: carryPairs521,
	fresh: limbRange{0, 2}, fits: fits521,
	scratch: "Elements are held halved, so this is 2ab. Of the vectors of 32 bytes at R8, 3j to 3j + 2 are the diagonals j and\n" +
		"j − 10 of the three parts of the first cut, 30 to 39 the columns 10 to 19, and 40 to 49 the columns 0 to 9."}

// fits521 counts the last limb twice. A limb of a block's vector is the sum of four limbs, a diagonal has up to six
// added and four taken off, and both have 32 bits. Sums may wrap on the way, but a column has to lie in [0, 2^64) when
// it carries. It starts from 2^62 − 2^36, the last from 2^63 − 2^36, and counts as up to 44 products: 20 doubled, two
// of them with a last limb. 2^56 is left for carries, below 2^38. A half is 2^25 + 2^15; limbs 0 and 10 of a product
// keep a carry of up to 2^12.
func fits521(a, b limbRange) bool {
	const half = 1<<25 + 1<<15
	p := a.times(b)
	widest := max(5*max(-a.lo, a.hi), 6*b.hi-4*b.lo, 4*b.hi-6*b.lo)
	return half*widest < 1<<31 && 44*half*half*float64(max(-p.lo, p.hi)) < 1<<62-1<<56
}

// spread521 takes the plane (L, H) = (b[j], b[j + 10]). For each part of the first cut, T(0), T(−) − T(0) and
// T(+) − T(0), it writes the diagonals j and j − 10 side by side.
func spread521(r VecPhysical, at Mem) {
	VPSLLVD(fourWords("doubles the low limb", both(1, 0)), r, Y13) // (2L, H)
	VPSHUFD(U8(swapHalves), r, Y15)
	VPSUBD(Y13, Y15, Y14) // (H − 2L, L − H)
	VPADDD(Y14, Y15, Y15) // (2H − 2L, 2L − H)
	for part, v := range Y[13:16] {
		VMOVDQU(v, at.Offset(32*part))
	}
}

func diagonals(part, j int) Mem { return vector(3*j + part) }

// diagonal loads diagonal l of a part, for −10 < l < 10.
func diagonal(part, l int, r Register) {
	if l < 0 {
		VMOVSHDUP(diagonals(part, l+10), r)
	} else {
		VMOVDQU(diagonals(part, l), r)
	}
}

// five makes a block of the second cut: five rows in Y0 to Y4, which start from zero if fresh. For shift 0 it is
// T(0)·(v0 + v1), for −5 (T(−) − T(0))·v1 and for 5 (T(+) − T(0))·v0. VMOVSHDUP brings high halves down, to where
// VPMULDQ reads; it only moves bits.
func five(part, shift int, fresh bool) {
	rows, v, d, products := Y[0:5], Y[5:10], Y10, Y[11:16]
	// limb loads limb j of the part's vector: v0 + v1, v1 or v0.
	limb := func(j int, r Register) {
		if part == 2 {
			VMOVDQU(plane(RSI, j), r)
			return
		}
		VMOVSHDUP(plane(RSI, j), r)
		if part == 0 {
			acc(VPADDD, plane(RSI, j), r)
		}
	}
	Comment(map[int]string{0: "T(0)·(v0 + v1)", -5: "(T(−) − T(0))·v1", 5: "(T(+) − T(0))·v0"}[shift] + ": the vector in Y5 to Y9, the rows in Y0 to Y4")
	for j, r := range v {
		if shift < 0 {
			limb(j+5, r)
			continue
		}
		limb(j, r)
		if shift == 0 {
			limb(j+5, d)
			acc(VPADDD, d, r)
		}
	}
	for _, l := range []int{0, 1, -1, 2, -2, 3, -3, 4, -4} { // diagonal 0 meets all rows
		diagonal(part, l+shift, d)
		if shift != 0 && l < 0 {
			diagonal(part, l, products[0])
			acc(VPSUBD, products[0], d)
		} else if shift != 0 {
			acc(VPSUBD, diagonals(part, l), d)
		}
		for j := max(0, -l); j < min(5, 5-l); j++ {
			if fresh && l == 0 {
				VPMULDQ(d, v[j], rows[j])
			} else {
				VPMULDQ(d, v[j], products[j])
				acc(VPADDQ, products[j], rows[l+j])
			}
		}
	}
}

// The columns lie behind the diagonals.
func highRow(j int) Mem { return vector(30 + j) }
func lowRow(j int) Mem  { return vector(40 + j) }

// ten makes a part of the first cut. Part 0 writes s where the high rows will be, part 1 adds s and writes the low
// rows, and part 2 adds s in place. All columns start from their share of 2^36·p, so that they stay positive.
func ten(part int) {
	out := highRow
	if part == 1 {
		out = lowRow
	}
	Comment([]string{"First cut, part 0: s = T(0)·(a0 + a1), plus starts", "First cut, part 1: columns 0 to 9 = s + (T(−) − T(0))·a1",
		"First cut, part 2: columns 10 to 19 = s + (T(+) − T(0))·a0"}[part] + ". Its blocks of five:")
	five(part, 0, true) // joins both halves of the rows
	for j, r := range Y[:5] {
		if part == 0 {
			acc(VPADDQ, fourWords("a limb of 2^36·p", mask26<<36), r)
			VMOVDQU(r, out(5+j))
		} else {
			VPADDQ(highRow(5+j), r, Y10)
			acc(VPADDQ, highRow(j), r)
			VMOVDQU(Y10, out(5+j))
		}
	}
	five(part, -5, false)
	for j, r := range Y[:5] {
		VMOVDQU(r, out(j))
	}
	five(part, 5, true)
	for j, r := range Y[:5] {
		acc(VPADDQ, out(5+j), r)
		VMOVDQU(r, out(5+j))
	}
}

// pair moves the low halves of high up beside those of r, and masks both.
func pair(r, high Register, mask Op) {
	VPSHUFD(U8(lowUp), high, high)
	VPBLENDD(U8(0xaa), high, r, r)
	VPAND(mask, r, r)
}

// product521 ends with two chains of carries. Columns 9 and 19 carry first, each into the other chain, so that only
// small carries are left at the ends.
func product521() {
	for part := range 3 {
		ten(part)
	}
	toLow, toHigh, last, top, high, masks := Y10, Y11, Y12, Y13, Y14, Y15
	Comment("Two chains of carries, from columns 0 and 10 up. Columns 19 and 9 carry into them first; 2^521 ≡ 1.")
	VMOVDQU(fourWords("two limbs of 26 bits", both(mask26, mask26)), masks)
	VMOVDQU(lowRow(9), last)
	VMOVDQU(highRow(9), top)
	acc(VPADDQ, fourWords("the top bit of 2^36·p", 1<<26<<36), top) // the rest of 2^36·p: the top limb has one bit more
	VPSRLQ(U8(27), top, toLow)
	VPSRLQ(U8(26), last, toHigh)
	VPAND(fourWords("26 bits", mask26), last, last)
	VPAND(fourWords("27 bits", mask27), top, top)
	for j, r := range Y[:9] {
		VPADDQ(lowRow(j), toLow, r)
		VPADDQ(highRow(j), toHigh, high)
		VPSRLQ(U8(26), r, toLow)
		VPSRLQ(U8(26), high, toHigh)
		pair(r, high, masks)
	}
	VPADDQ(last, toLow, Y9)
	VPADDQ(top, toHigh, high)
	VPSRLQ(U8(26), Y9, toHigh)
	VPSRLQ(U8(27), high, toLow)
	pair(Y9, high, fourWords("limbs 9 and 19", both(mask26, mask27)))
	acc(VPSLLQ, U8(32), toHigh)
	acc(VPADDD, toLow, Y0)
	acc(VPADDD, toHigh, Y0)
}

// carryPairs521 carries each limb into the next. The carries of plane 9 change halves: limb 9 carries into limb 10, and
// limb 19 into limb 0.
func carryPairs521() {
	in, out, masks := Y10, Y11, Y15
	VMOVDQU(fourWords("two limbs of 26 bits", both(mask26, mask26)), masks)
	VPSRAVD(fourWords("widths of limbs 9 and 19", both(26, 27)), Y9, in)
	VPSHUFD(U8(swapHalves), in, in)
	VPAND(fourWords("limbs 9 and 19", both(mask26, mask27)), Y9, Y9)
	for _, r := range Y[:9] {
		VPSRAD(U8(26), r, out)
		VPAND(masks, r, r)
		acc(VPADDD, in, r)
		in, out = out, in
	}
	acc(VPADDD, in, Y9)
}
