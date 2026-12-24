package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
)

// P-384 has eight limbs of 48 bits. With x = 2^48 and z = 2^32, x^8 ≡ 1 + x² + z·(x² − 1). A unit is 2^48.
var ifma384 = &ifmaField{
	name:     "384",
	limbs:    8,
	a:        16,
	b:        24,
	fresh:    fresh384,
	loose:    func(int) span { return span{0, 3<<48 - 1} },
	multiple: multiple384,
	negation: limbs384(3, 2),
	carrySum: carrySum384,
	product:  times384,
	gives:    "It returns limbs, and needs the mask in K1.",
	carry:    func(_ *graph, c element, _ offsets) element { return c },
	order:    []int{7, 6, 5, 4, 3, 2, 1, 0},
	masks:    maskSet{byteMask},
	twice:    twice384(),
	step:     [5]offsets{raised384(3, 0, 0, 0), raised384(2, 0, 0, 0)},
	slack:    [4]int64{0, 9 << 45, 0, 0},
}

var p384 = elliptic.P384().Params().P

func fresh384(int) span { return span{0, 9 << 45} }

// bitsFrom returns the 64 bits of x from bit n on.
func bitsFrom(x *big.Int, n int) int64 {
	w := new(big.Int).Rsh(x, uint(n))
	return int64(w.And(w, new(big.Int).SetUint64(1<<64-1)).Uint64())
}

// limbs384 cuts n·p into limbs, the last of any size, and has each borrow some units from the next.
func limbs384(n, borrow int64) (l []int64) {
	x := new(big.Int).Mul(p384, big.NewInt(n))
	for k := range 8 {
		limb := bitsFrom(x, 48*k)
		if k < 7 {
			limb = limb&(1<<48-1) + borrow<<48
		}
		if k > 0 {
			limb -= borrow
		}
		l = append(l, limb)
	}
	return l
}

func multiple384(n int64) []int64 { return limbs384(n+1, n) }

func raised384(units ...int64) (o offsets) {
	for l := range o.raise {
		for k := range 8 {
			o.raise[l][k] = units[l]
		}
	}
	return o
}

// The sums of fold384 begin with constants. They add to the product: top[i]·16·(x^(12+i) − x^(8+i)), middle[0]·16·x^8,
// middle[1]·16·x^11, cross[i]·16·(x^(4+i) − x^(8+i)), bottom[i]·16·(x^i − x^(4+i)), five·x^5 and ten·x^10.
type starts384 struct {
	top, cross, bottom [4][4]int64
	middle             [2][4]int64
	five, ten          [4]int64
}

// fold384 multiplies by Karatsuba's method on halves of four limbs, and begins the fold (chapter 10).
// With c[j] the columns of a·b and h[j] = c[8 + j], limb j is worth s[j] + z·(h[j − 2] − h[j]) for
// s[j] = c[j] + h[j] + h[j − 2]. What h[6], h[7] and the carry out of limb 7 give at x^8 and x^9 is added to h[0] to h[2]
// first. top is what lies above the low four bytes of limb 7.
//
// P, R and M are the columns of the low halves, the high halves and their sums. Then h[4 + i] = R[4 + i],
// h[i] = M[4 + i] + R[i] − P[4 + i] − R[4 + i], c[i] = P[i], and c[i] + h[i] + c[4 + i] + h[4 + i] = M[i] + M[4 + i].
func fold384(g *graph, a, b element, k *starts384) (s, h element, top *value) {
	type half func(v element, i int) *value
	P := func(v element, i int) *value { return v[i] }
	R := func(v element, i int) *value { return v[4+i] }
	M := func(v element, i int) *value { return g.add(v[i], v[4+i]) }
	// Column c has the low halves of the products a[i]·b[c − i], and 16 times the high halves of those of column c − 1.
	sum := func(multiply func(sum, x, y *value) *value, x *value, of half, c int) *value {
		for i := max(0, c-3); i <= min(c, 3); i++ {
			x = multiply(x, of(a, i), of(b, c-i))
		}
		return x
	}
	lows := func(x *value, of half, c int) *value { return sum(g.mulLow, x, of, c) }
	highs := func(x *value, of half, c int) *value { return sum(g.mulHigh, x, of, c-1) }

	s, h = make(element, 8), make(element, 8)
	g.note("h[7] to h[4]: the upper columns of R")
	for i := 3; i >= 0; i-- {
		h[4+i] = lows(g.shl(highs(g.seed(k.top[i]), R, 4+i), 4), R, 4+i)
	}
	for i := 3; i >= 0; i-- {
		// (1 + z)·h[6 + i] joins column 8 + i: h and the low 52 bits of z·h there, the rest one column up.
		g.note(fmt.Sprintf("h[%d], s[%[1]d] and s[%d]: columns %[1]d and %[2]d of P and M, column %[1]d of R", i, 4+i))
		var highM, lowM *value
		if i == 1 || i == 2 {
			highM = g.sar(h[5+i], 20)
		} else {
			highM = g.seed(k.middle[i/3])
		}
		highM = highs(highM, M, 4+i)
		high := g.shl(g.sub(highs(highM, R, i), highs(g.seed(k.cross[i]), P, 4+i)), 4)
		switch i {
		case 0, 1: // not by mulLow: h leaves 52 bits, but only its low 20 count
			lowM = g.op(vpmadd52luq, nothing, allLanes, h[6+i], h[6+i], g.constant(all(1<<32)),
				func(h, _ span) span { return plus(h, span{0, 1<<52 - 1}) })
		case 2:
			lowM = g.seed(k.ten)
		case 3:
			lowM = g.zero()
		}
		lowM = lows(lowM, M, 4+i)
		below := h[2+i]
		if i == 0 { // the carry out of limb 7 is in h[0] but not in the sums of M
			top = g.add(g.sar(s[7], 32), g.sub(h[5], h[7]))
			// Not by shr: top can be negative without starts. With them times384 checks that it is not.
			carry := g.op(vpsrlq, 16, allLanes, nil, nil, top, func(_, a span) span { return span{a.lo >> 16, a.hi >> 16} })
			high, below = g.add(high, carry), g.add(below, carry)
		}
		h[i] = g.add(g.sub(lows(lowM, R, i), lows(h[4+i], P, 4+i)), high)
		if i > 0 {
			s[i] = g.add(h[i], lows(g.shl(highs(g.seed(k.bottom[i]), P, i), 4), P, i))
		} else {
			s[i] = lows(h[i], P, i)
		}
		s[4+i] = g.add(lows(lowM, M, i), g.shl(highs(highM, M, i), 4))
		if i == 1 {
			s[5] = g.add(s[5], g.seed(k.five))
		}
		s[4+i] = g.sub(g.add(s[4+i], below), s[i])
	}
	s[2], s[3] = g.add(s[2], h[0]), g.add(s[3], h[1])
	return s, h, top
}

// times384 returns the limbs of a·b. With v = (s[j] >> 32) + h[j − 2] − h[j], limb j is four bytes of s[j], two of v, and
// what is left of the v below, which brings the raise along. No v may be negative. VPSHUFB under a mask joins the bytes,
// and VPSHRDQ shifts v and puts the raise above it, in one instruction each.
func times384(g *graph, a, b element, o offsets) element {
	_, bare, _ := fold384(newGraph(), a, b, new(starts384))
	s, h, top := fold384(g, a, b, chooseStarts(bare, o))
	order := func(first int64) int64 { return -1<<63 | 0x80<<48 | (first+1)<<40 | first<<32 | 0x80808080 } // two bytes, two zeros
	twoBytes := g.constant([4]int64{order(0), order(8), order(0), order(8)})
	g.note("the rest of the fold and the carry, from limb 0 up")
	limb := make(element, 8)
	var below *value
	for j := range limb {
		v := top
		if j < 2 {
			v = g.sub(g.sar(s[j], 32), h[j])
		} else if j < 7 {
			v = g.add(g.sar(s[j], 32), g.sub(h[j-2], h[j]))
		}
		var raise [4]int64
		for l := range raise {
			natural(v.ranges[l])
			raise[l] = o.raise[l][j]
		}
		limb[j] = g.op(vpshufb, nothing, byteMask, s[j], v, twoBytes, nil)
		limb[j].ranges = same(0, 1<<48-1) // whatever s[j] and v are, since the two top bytes are zero
		if j == 0 {
			limb[j] = g.add(limb[j], g.seed([4]int64{raise[0] << 48, raise[1] << 48, raise[2] << 48, raise[3] << 48}))
		} else {
			limb[j] = g.add(limb[j], g.op(vpshrdq, 16, allLanes, nil, below, g.seed(raise),
				func(v, r span) span { return span{v.lo>>16 + r.lo<<48, v.hi>>16 + r.lo<<48} }))
		}
		below = v
	}
	return limb
}

// chooseStarts puts h[0] and h[1] below zero and each other h[j] below h[j − 2], where bare has their ranges without
// starts. All starts and the raise add up to a multiple of p, by the weights stated at starts384. Wrong weights would put a
// constant on every product, which TestFields and TestChains see.
func chooseStarts(bare element, o offsets) *starts384 {
	k := new(starts384)
	power := func(c int64, i int) *big.Int { return new(big.Int).Lsh(big.NewInt(c), uint(48*i)) }
	apart := func(c int64, i, j int) *big.Int { return new(big.Int).Sub(power(c, i), power(c, j)) }
	for l := range 4 {
		var want [8]int64 // sixteenths of what is added to h[j], with 2^53 to spare for s >> 32 and what follows
		for j := range want {
			want[j] = -(bare[j].ranges[l].hi + 1<<53) / 16
			if j > 1 {
				want[j] += want[j-2] + bare[j-2].ranges[l].lo/16
			}
		}
		want[6] &^= 1<<16 - 1 // so that z times it has no low 52 bits
		want[7] &^= 1<<16 - 1
		for i := range 4 {
			k.top[i][l] = want[4+i]
		}
		k.middle[0][l] = want[0] + want[4] - want[6]
		k.cross[1][l] = -(want[1] + want[5] - want[7] - want[6]>>16)
		k.ten[l] = 16 * (want[2] + want[6] - want[7]>>16)
		k.middle[1][l] = want[3] + want[7]

		rest := new(big.Int) // what is still to be added, modulo p
		for i := range 4 {
			rest.Sub(rest, apart(16*k.top[i][l], 12+i, 8+i))
			rest.Sub(rest, apart(16*k.cross[i][l], 4+i, 8+i))
		}
		rest.Sub(rest, power(16*k.middle[0][l], 8)).Sub(rest, power(16*k.middle[1][l], 11)).Sub(rest, power(k.ten[l], 10))
		for j := range 8 {
			rest.Sub(rest, power(o.raise[l][j], j+1))
		}
		rest.Mod(rest, p384)
		for bitsFrom(rest, 0)&15 != 0 {
			rest.Add(rest, p384)
		}
		// It is added from the lowest bits up. Step j changes starts by t, which adds t·weight[j] = t·16·x^j·(…) and leaves h
		// as it is, but for a small change of h[0].
		x8 := new(big.Int).Sub(power(1, 8), p384)
		weight := []*big.Int{x8.Lsh(x8, 4), apart(16, 1, 5), apart(16, 2, 6), apart(16, 3, 7), power(16, 4), power(16, 5), power(16, 6), power(16, 7)}
		for j, w := range weight {
			t := bitsFrom(rest, 48*j+4)
			if j == 0 {
				t *= 1 + 1<<32 // 1/(1 − z) modulo 2^48
			}
			if j < 7 {
				t &= 1<<48 - 1
			}
			rest.Sub(rest, new(big.Int).Mul(w, big.NewInt(t)))
			switch j {
			case 0:
				k.middle[0][l] += t
			case 1, 2, 3:
				k.bottom[j][l] += t
			case 4:
				k.cross[0][l] += t
				k.middle[0][l] += t
			case 5:
				k.five[l] += 16 * t
			case 6:
				k.cross[2][l] += t
				k.ten[l] += 16 * t
			case 7:
				k.cross[3][l] += t
				k.middle[1][l] += t
			}
		}
		if rest.Sign() != 0 {
			fail("the starts do not add up")
		}
	}
	return k
}

// twice384 has H three units up, and G two.
func twice384() twiceOffsets {
	return twiceOffsets{
		first:  raised384(0, 2, 0, 0),
		second: raised384(0, 0, 0, 3),
		state: func(k int) ranges {
			return ranges{fresh384(k), fresh384(k), fresh384(k), {19 << 45, 42 << 45}}
		},
		enter: func(g *graph, x element) (e element) {
			for k, three := range multiple384(3) {
				e = append(e, g.add(x[k], g.constant([4]int64{0, 0, 0, three})))
			}
			return e
		},
	}
}

// carrySum384 carries a sum. The carry out of the last limb weighs x^8, and returns before the other limbs carry.
func carrySum384(g *graph, c element) element {
	c = slices.Clone(c)
	top := g.shr(c[7], 48)
	c[7] = g.low(c[7], 48)
	c[0] = g.sub(g.add(c[0], top), g.shl(top, 32))
	c[2] = g.add(g.add(c[2], top), g.shl(top, 32))
	for k := 7; k > 0; k-- {
		c[k] = g.add(c[k], g.shr(c[k-1], 48))
		c[k-1] = g.low(c[k-1], 48)
	}
	return c
}
