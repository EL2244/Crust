package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

const mask24 = 1<<24 - 1

// With x = 2^24, x^16 ≡ 1 + x^4 + 2^8·(x^5 − x). A product is cut twice by Karatsuba's rule: for a = a0 + y·a1 and b
// alike, the middle part is a0·b0 + a1·b1 + (a1 − a0)·(b0 − b1). The first cut, in product384, has y = x^8 and parts the
// low halves of the planes from the high ones. The second, in eight, has y = x^4 and parts planes 0 to 3 from 4 to 7.
var pairs384 = pairs{name: "Pairs384", planes: 8, spread: func(r VecPhysical, at Mem) { VMOVDQU(r, at) },
	scratch: "Of the vectors of 32 bytes at R8, 3j is plane j of b, and for j < 4, 3j + 1 and 3j + 2 are differences of planes of a\n" +
		"and of b. 24 to 39 are the columns c(0) to c(15), 40 to 54 the columns h(0) to h(14) above them, 56 to 59 hold L[0]\n" +
		"to L[3] of the second cut, and 60 to 67 U[0] to U[7] of the first.",
	product: product384, carry: carryPairs384, fresh: limbRange{-1, 1}, fits: fits384}

// fits384: sums may wrap on the way, but a limb has to lie in [0, 2^64) when it carries. It starts from 2^63. Column c(j)
// has j + 1 products and h(j) has 15 − j, and h(0) to h(2) take 3, 2 and 1 more from h(12) to h(14). So the difference
// that the fold takes 2^8 times has up to 18 + 11 products, in limb 5, and the three other columns up to 34, counted as
// 48. 2^57 is left for carries, below 2^40, and for the parts of h(11) to h(14), below 2^41, both also times 2^8. These
// four columns have up to 4 products, which the check keeps far below their raise of 2^56. A factor is a sum of up to
// four limbs, in 32 bits. A half is 2^23 + 2^16, for limbs 7 and 15 of a product keep a carry of up to 2^16.
func fits384(a, b limbRange) bool {
	const half = 1<<23 + 1<<16
	p := a.times(b)
	column := (29<<8 + 48) * half * half * float64(max(-p.lo, p.hi))
	return column < 1<<63-1<<57 && 4*half*max(-a.lo, a.hi, -b.lo, b.hi) < 1<<31
}

// pick384 sets r to the limbs of a part from a plane (x0, x1): to x0, x1 or sign·(x1 − x0), in the low halves, where
// VPMULDQ reads. VMOVSHDUP brings high halves down within a load; it only moves bits. It overwrites Y15.
func pick384(part, sign int, r VecPhysical, plane Mem) {
	switch {
	case part == 0:
		VMOVDQU(plane, r)
	case part == 1:
		VMOVSHDUP(plane, r)
	case sign > 0:
		VMOVSHDUP(plane, r)
		acc(VPSUBD, plane, r)
	default:
		VMOVDQU(plane, r)
		VMOVSHDUP(plane, Y15)
		acc(VPSUBD, Y15, r)
	}
}

// In the scratch lie the columns c(0) to c(15), the high columns h(j) = c(16 + j), and sums that are kept.
func c384(k int) Mem    { return vector(24 + k) }
func h384(j int) Mem    { return c384(16 + j) }
func kept384(i int) Mem { return c384(32 + i) }

// The planes of the factors. Those from 8 on are the differences for the second cut.
func a384(j int) Mem {
	if j >= 8 {
		return vector(3*(j-8) + 1)
	}
	return plane(RSI, j)
}

func b384(j int) Mem { return vector(3*(j%8) + j/8*2) }

// eight makes the fifteen columns of a part of the first cut and hands each to put, which may overwrite Y14 and Y15.
// The blocks of the second cut are L, H and D, of seven columns. With U[j] = L[4 + j] + H[j] and j < 4, the columns j,
// 4 + j, 8 + j and 12 + j are L[j], L[j] + U[j] + D[j], U[j] + H[4 + j] + D[4 + j] and H[4 + j]; column 11 is U[3] alone.
// L is summed in Y6 to Y12. Then Y10 to Y13 go on as U, and Y6 to Y8 take H[4] to H[6].
func eight(part int, put func(k int, r VecPhysical)) {
	x, y, t := Y[0:4], Y4, Y5
	// block adds the seven columns of a block to sums, of which those from fresh on are set.
	block := func(sums []VecPhysical, fresh int, loadY func(j int)) {
		for j := range 4 {
			loadY(j)
			for i := range 4 {
				if i+j >= fresh && (j == 0 || i == 3) {
					VPMULDQ(y, x[i], sums[i+j])
				} else {
					VPMULDQ(y, x[i], t)
					acc(VPADDQ, t, sums[i+j])
				}
			}
		}
	}
	low, u := Y[6:10], Y[10:14]
	Comment("block L, of planes 0 to 3")
	for i, r := range x {
		pick384(part, 1, r, a384(i))
	}
	block(Y[6:13], 0, func(j int) { pick384(part, -1, y, b384(j)) })
	for j, r := range low {
		put(j, r)
		VMOVDQU(r, kept384(j))
	}
	high := low[:3]
	Comment("block H, of planes 4 to 7, on top of L[4] to L[6]")
	for i, r := range x {
		pick384(part, 1, r, a384(4+i))
	}
	block(slices.Concat(u, high), 3, func(j int) { pick384(part, -1, y, b384(4+j)) })
	put(11, u[3])
	for j, r := range high {
		put(12+j, r)
		acc(VPADDQ, u[j], r)
	}
	Comment("block D, of the differences, on top of the middle columns")
	for j, r := range u {
		acc(VPADDQ, kept384(j), r)
		pick384(part, 1, x[j], a384(8+j))
	}
	block(slices.Concat(u, high), 7, func(j int) { pick384(part, -1, y, b384(8+j)) })
	for j, r := range slices.Concat(u, high) {
		put(4+j, r)
	}
}

// pairStarts384 are the starts of the limbs: 2^63, which keeps them positive for unsigned shifts, and low bits. h(11) to
// h(14) are raised by 2^56 where they are cut, and 2^23 is taken off each limb in the end. The low bits make all this add
// up to a multiple of p.
func pairStarts384() (s [16]uint64) {
	sum := new(big.Int)
	for k := range uint(16) {
		sum.Sub(sum, new(big.Int).Lsh(big.NewInt(1<<40-1), 24*k+23)) // 2^63 − 2^23
	}
	for j := range uint(4) {
		sum.Sub(sum, new(big.Int).Lsh(big.NewInt(1), 24*(16+j)+56+8))
	}
	sum.Mod(sum, elliptic.P384().Params().P)
	for k := range s {
		s[k] = 1<<63 + new(big.Int).Rsh(sum, uint(24*k)).Uint64()&mask24
	}
	return s
}

func product384() {
	// store adds what is given to r, which it keeps, and stores the sum.
	store := func(r VecPhysical, to Mem, more ...Mem) {
		for _, m := range more {
			VPADDQ(m, r, Y15)
			r = Y15
		}
		VMOVDQU(r, to)
	}
	Comment("The first cut pairs limb j with j + 8, the halves of a plane. The differences of planes are for the second.")
	for j := range 4 {
		VMOVDQU(a384(4+j), Y0)
		acc(VPSUBD, a384(j), Y0)
		VMOVDQU(Y0, a384(8+j))
		VMOVDQU(b384(j), Y1)
		acc(VPSUBD, b384(4+j), Y1)
		VMOVDQU(Y1, b384(8+j))
	}
	// With U[k] = P0[8 + k] + P1[k] and k < 8, the columns 8 + k, 16 + k and 24 + k are P0[k] + U[k] + P2[k],
	// U[k] + P1[8 + k] + P2[8 + k] and P1[8 + k]. No part reads a column or U that it writes, so the order of k is free.
	u := func(k int) Mem { return kept384(4 + k) }
	Comment("P0 = a0·b0, to c(0) to c(14)")
	eight(0, func(k int, r VecPhysical) { store(r, c384(k)) })
	Comment("P1 = a1·b1, to U[k] = P0[8 + k] + P1[k] and to h(7) to h(14)")
	eight(1, func(k int, r VecPhysical) {
		switch {
		case k < 7:
			store(r, u(k), c384(8+k))
		case k == 7:
			store(r, u(k))
			store(r, h384(k))
		default:
			store(r, h384(k))
		}
	})
	Comment("P2 = (a1 − a0)·(b0 − b1), which completes c(8) to c(15) and h(0) to h(6)")
	eight(2, func(k int, r VecPhysical) {
		if k < 8 {
			store(r, c384(8+k), u(k), c384(k))
		} else {
			store(r, h384(k-8), u(k-8), h384(k))
		}
	})
	Comment("x^16 ≡ 1 + x^4 + 2^8·(x^5 − x) for x = 2^24. By x^4, h(12) to h(14) reach h(0) to h(2). By 2^8·x^5, h(11 + j)",
		"reaches h(j). It is raised by 2^56 and cut at bit 16: the low part goes to h(j), times 2^8, and the rest to h(j + 1).")
	for j := range 5 {
		VMOVDQU(h384(j), Y0)
		if j < 3 {
			acc(VPADDQ, h384(12+j), Y0)
		}
		if j > 0 {
			acc(VPADDQ, Y1, Y0)
		}
		if j < 4 {
			VMOVDQU(h384(11+j), Y1)
			acc(VPADDQ, fourWords("2^56", 1<<56), Y1)
			VPSLLQ(U8(48), Y1, Y2)
			acc(VPSRLQ, U8(40), Y2)
			acc(VPSRLQ, U8(16), Y1)
			acc(VPADDQ, Y2, Y0)
		}
		VMOVDQU(Y0, h384(j))
	}
	// fold leaves limb j in the low bits of r, and replaces the carry that comes in by the one that goes out.
	starts, d := pairStarts384(), Y12
	fold := func(j int, r, carry VecPhysical, in bool) {
		Commentf("limb %d", j)
		VMOVDQU(c384(j), r)
		acc(VPADDQ, fourWords(fmt.Sprint("start of limb ", j), starts[j]), r)
		if j < 15 {
			acc(VPADDQ, h384(j), r)
		}
		if j >= 4 {
			acc(VPADDQ, h384(j-4), r)
		}
		if j >= 5 {
			VMOVDQU(h384(j-5), d)
			acc(VPSUBQ, h384(j-1), d)
			acc(VPSLLQ, U8(8), d)
			acc(VPADDQ, d, r)
		} else if j > 0 {
			VMOVDQU(h384(j-1), d)
			acc(VPSLLQ, U8(8), d)
			acc(VPSUBQ, d, r)
		}
		if in {
			acc(VPADDQ, carry, r)
		}
		VPSRLQ(U8(24), r, carry)
	}
	Comment("Limb j is c(j) + h(j) + h(j − 4) + 2^8·(h(j − 5) − h(j − 1)), on a start of 2^63 that keeps it positive.",
		"The last two limbs of each half carry first, so that the halves end with small carries.")
	toLow, toHigh, high, masks := Y9, Y10, Y14, Y15
	VMOVDQU(fourWords("two limbs of 24 bits", both(mask24, mask24)), masks)
	fold(6, Y6, toLow, false)
	fold(14, Y8, toHigh, false)
	fold(7, Y7, toLow, true)
	fold(15, high, toHigh, true)
	pair(Y7, high, masks)
	Comment("Limb 15 carries into h(0), which no limb so far has read, and limb 7 into limb 8.")
	acc(VPADDQ, h384(0), toHigh)
	VMOVDQU(toHigh, h384(0))
	VMOVDQA(toLow, toHigh)
	for j, r := range Y[:6] {
		fold(j, r, toLow, j > 0)
		fold(8+j, high, toHigh, true)
		pair(r, high, masks)
	}
	Comment("The chains end at limbs 6 and 14, whose carries stop in 7 and 15. Subtracting 2^23 centres each limb on zero.")
	VPAND(fourWords("24 bits", mask24), Y6, Y6)
	VPAND(fourWords("24 bits", mask24), Y8, Y8)
	acc(VPADDQ, toLow, Y6)
	VPADDQ(toHigh, Y8, high)
	VPSRLQ(U8(24), Y6, toLow)
	VPSRLQ(U8(24), high, toHigh)
	acc(VPSLLQ, U8(32), toHigh)
	acc(VPADDD, toLow, Y7)
	acc(VPADDD, toHigh, Y7)
	pair(Y6, high, masks)
	VMOVDQU(fourWords("2^23 twice", both(1<<23, 1<<23)), masks)
	for _, r := range Y[:8] {
		acc(VPSUBD, masks, r)
	}
}

// carryPairs384 carries each limb into the next, and the last into the limbs 0, 1, 4 and 5. The carries of plane 7 change
// halves: limb 7 carries into limb 8, and limb 15 into limb 0. The carry out of a limb of 32 bits is at most
// 2^7, so even 2^8 times that keeps a limb within u.
func carryPairs384() {
	in, out, last, masks := Y10, Y11, Y12, Y15
	VMOVDQU(fourWords("two limbs of 24 bits", both(mask24, mask24)), masks)
	VPSRAD(U8(24), Y7, in)
	VPSRLQ(U8(32), in, last)
	VPSHUFD(U8(swapHalves), in, in)
	VPAND(masks, Y7, Y7)
	for _, r := range Y[:7] {
		VPSRAD(U8(24), r, out)
		VPAND(masks, r, r)
		acc(VPADDD, in, r)
		in, out = out, in
	}
	acc(VPADDD, in, Y7)
	acc(VPADDD, last, Y4)
	VPSLLD(U8(8), last, last)
	acc(VPADDD, last, Y5)
	acc(VPSUBD, last, Y1)
}
