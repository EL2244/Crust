package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
)

// P-384 has eight limbs of 48 bits. With x = 2^48 and z = 2^32, x^8 ≡ 1 + x² + z·(x² − 1). A unit is 2^48.
var ifma384 = &ifmaField{
	name:     "ifma384",
	prime:    p384,
	format:   format{[]int{0, 1, 2, 3, 4, 5, 6, 7}, []int{0, 48, 96, 144, 192, 240, 288, 336, 384}},
	a:        16,
	b:        24,
	fresh:    fresh384,
	loose:    func(int) span { return span{0, 3<<48 - 1} },
	multiple: multiple384,
	negation: limbs384(3, 2),
	carrySum: carrySum384,
	product:  times384,
	carry:    func(_ *graph, c element, _ offsets) element { return c },
	order:    []int{7, 6, 5, 4, 3, 2, 1, 0},
	masks:    maskSet{byteMask},
	needs:    "K1 has the upper four bytes of each word.",
	gives:    "limb",
	twice:    twice384(),
	// r and E are differences. These raises, and those of twice384, are the least that pass the graph's checks.
	step:   [5]offsets{raised384(3, 0, 0, 0), raised384(2, 0, 0, 0)},
	above:  raised384(2, 2, 2, 2),
	spaced: 1,
	slack:  [4]int64{0, 9 << 45, 0, 0},
}

var p384 = elliptic.P384().Params().P

func fresh384(int) span { return span{0, 9 << 45} }

// limbs384 cuts n·p into limbs, the last of any size, and has each borrow some units from the next.
func limbs384(n, borrow int64) (l []int64) {
	x := new(big.Int).Mul(p384, big.NewInt(n))
	for k := range 8 {
		limb := bitsOf(x, 48*k, 62)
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

// bitsOf returns n bits of x, in two's complement, from bit at on.
func bitsOf(x *big.Int, at, n int) int64 {
	y := new(big.Int).Rsh(x, uint(at))
	return y.And(y, big.NewInt(1<<n-1)).Int64()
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
// middle[1]·16·x^11, cross[i]·16·(x^(4+i) − x^(8+i)), bottom[i]·16·(x^i − x^(4+i)) for i > 0, five·x^5 and ten·x^10.
type starts384 struct {
	top, cross, bottom [4][4]int64
	middle             [2][4]int64
	five, ten          [4]int64
	inLanes            bool
	quick              bool
}

// fold384 multiplies by Karatsuba's method on halves of four limbs, and begins the fold (chapter 10).
// With c[j] the columns of a·b and h[j] = c[8 + j], limb j is worth s[j] + z·(h[j − 2] − h[j]) for
// s[j] = c[j] + h[j] + h[j − 2]. What h[6], h[7] and the carry out of limb 7 give at x^8 and x^9 is added to h[0] to h[2]
// first. top is what lies above the low four bytes of limb 7.
//
// If a and b have two elements in a row, both products go into the same sums; less is taken off.
//
// P, R and M are the columns of the low halves, the high halves and their sums. Then h[4 + i] = R[4 + i],
// h[i] = M[4 + i] + R[i] − P[4 + i] − R[4 + i], c[i] = P[i], and c[i] + h[i] + c[4 + i] + h[4 + i] = M[i] + M[4 + i].
// So s[4 + i] is that sum plus h[2 + i], less c[i] + h[i]. What lowM and highM begin with goes into both the sum and
// h[i], and drops out of s[4 + i]. In the code, P, R and M pick the limbs from which these columns are made.
func fold384(g *graph, a, b element, less *element, start *starts384) (s, h element, top *value) {
	squares := slices.Equal(a, b) && (lanes == 2 || start.inLanes)
	type half func(v element, i int) *value
	P := func(v element, i int) *value { return v[i] }
	R := func(v element, i int) *value { return v[4+i] }
	M := func(v element, i int) *value {
		return g.add(v[i], v[4+i]).as("%s+%s", v[i].name, v[4+i].name)
	}
	// Column c has the low halves of the products a[i]·b[c − i], and 16 times the high halves of those of column c − 1.
	sum := func(name string, multiply func(_, _, _ *value) *value, x *value, of half, c int) *value {
		if squares && (start.inLanes || of(a, 0).op != "VPADDQ") { // twice a limb of M could leave 52 bits
			return halfSquare(g, name, multiply, x, func(i int) *value { return of(a, i) }, c)
		}
		for p := 0; p < len(a); p += 8 {
			for i := max(0, c-3); i <= min(c, 3); i++ {
				x = multiply(x, of(a[p:], i), of(b[p:], c-i)).as("%s", name)
			}
		}
		return x
	}
	lows := func(name string, x *value, of half, c int) *value { return sum(name, g.mulLow, x, of, c) }
	highs := func(name string, x *value, of half, c int) *value { return sum(name, g.mulHigh, x, of, c-1) }

	// beside adds x behind the products, if quick, so that they need not wait for it.
	beside := func(products func(string, *value, half, int) *value, name string, x *value, of half, c int) *value {
		if empty := c == 7 || c == 0 && name[0] == 'h'; start.quick && !empty {
			return g.add(products(name, g.zero(), of, c), x)
		}
		return products(name, x, of, c)
	}

	s, h = make(element, 8), make(element, 8)
	g.note = "h[4] to h[7]"
	for i := 3; i >= 0; i-- {
		name := fmt.Sprint("h", 4+i)
		h[4+i] = beside(lows, name, g.shl(highs("high "+name, g.seed(start.top[i]).as("top[%d]", i), R, 4+i), 4).as("%s", name), R, 4+i)
	}
	for i := 3; i >= 0; i-- {
		// (1 + z)·h[6 + i] joins column 8 + i: h and the low 52 bits of z·h there, the rest one column up.
		g.note = fmt.Sprintf("h[%d], s[%[1]d] and s[%d]", i, 4+i)
		called := func(format string) string { return fmt.Sprintf(format, 4+i, i) } // for remarks
		var highM, lowM *value
		if i == 1 || i == 2 {
			highM = g.sar(h[5+i], 20).as("high z·h%d", 5+i)
		} else {
			highM = g.seed(start.middle[i/3]).as("middle[%d]", i/3)
		}
		var late *value // if quick, what comes from h[6], h[7] and top joins h[i] and s[i] last
		join := func(x *value) *value {
			if late != nil {
				x = g.add(late, x)
			}
			late = x
			return g.zero()
		}
		if start.quick && (i == 1 || i == 2) {
			highM = join(g.shl(highM, 4))
		}
		highM = highs(called("high M%[1]d"), highM, M, 4+i)
		high := g.shl(g.sub(beside(highs, called("high (M%d + R%d)"), highM, R, i),
			highs(called("high P%[1]d"), g.seed(start.cross[i]).as("cross[%d]", i), P, 4+i)), 4).as("high h%d", i)
		switch i {
		case 0, 1:
			// h is negative, but the low 52 bits of z·h depend on its low 20 alone.
			lowM = argued(g.op("VPMADD52LUQ", nothing, allLanes, h[6+i], h[6+i], g.constant(all(1<<32)).as("z"), unknown),
				func(l int) span { return plus(h[6+i].ranges[l], span{0, 1<<52 - 1}) })
		case 2:
			lowM = g.seed(start.ten).as("ten")
		case 3:
			lowM = g.zero()
		}
		if start.quick && i < 2 {
			lowM = join(lowM)
		}
		lowM = lows(called("low M%[1]d"), lowM.as("low M%d", 4+i), M, 4+i)
		below := h[2+i]
		if i == 0 { // the carry out of limb 7 is in h[0] but not in the sums of M
			top = g.add(g.sar(s[7], 32), g.sub(h[5], h[7])).as("top")
			// times384 checks that top is not negative; without starts it is.
			carry := argued(g.op("VPSRLQ", 16, allLanes, nil, nil, top, unknown),
				func(l int) span { return span{top.ranges[l].lo >> 16, top.ranges[l].hi >> 16} })
			if late != nil {
				late = g.add(late, carry)
			} else {
				high, below = g.add(high, carry), g.add(below, carry)
			}
		}
		h[i] = g.add(g.sub(beside(lows, called("low (M%d + R%d)"), lowM, R, i), lows(called("(h%d + low P%[1]d)"), h[4+i], P, 4+i)), high).as("h%d", i)
		if i > 0 {
			s[i] = g.add(h[i], lows(called("P%[2]d"), g.shl(highs(called("high P%[2]d"), g.seed(start.bottom[i]).as("bottom[%d]", i),
				P, i), 4), P, i)).as("c%d + h%[1]d", i)
		} else {
			s[i] = lows("(c0 + h0)", h[i], P, i)
		}
		s[4+i] = g.add(lows(called("low (M%d + M%d)"), lowM, M, i),
			g.shl(highs(called("high (M%d + M%d)"), highM, M, i), 4)).as("M%d + M%d", 4+i, i)
		if i == 1 {
			s[5] = g.add(s[5], g.seed(start.five).as("five"))
		}
		s[4+i] = g.sub(g.add(s[4+i], below), s[i]).as("s%d", 4+i)
		if late != nil {
			h[i], s[i] = g.add(h[i], late), g.add(s[i], late)
		}
		if less != nil {
			s[i], s[4+i] = g.sub(s[i], (*less)[i]), g.sub(s[4+i], (*less)[4+i])
		}
	}
	s[2], s[3] = g.add(s[2], h[0]).as("s2"), g.add(s[3], h[1]).as("s3")
	return s, h, top
}

// times384 returns the limbs of a·b. With v = (s[j] >> 32) + h[j − 2] − h[j], limb j is four bytes of s[j], two of v, and
// what is left of the v below, which brings the raise along. No v may be negative.
func times384(g *graph, a, b element, o offsets) element {
	x, y, t := a, b, newGraph()
	if o.widest > 0 {
		x, y = nil, nil
		for i := range a {
			x, y = append(x, t.arrives(nothing, same(0, o.widest))), append(y, t.arrives(nothing, same(0, o.widest)))
			within(element{a[i], b[i]}, func(int) ranges { return x[0].ranges })
		}
	}
	_, bare, _ := fold384(t, x, y, nil, new(starts384))
	start := chooseStarts(bare, o)
	start.inLanes, start.quick = o.widest > 0, o.quick
	s, h, top := fold384(g, a, b, o.less, start)
	even, odd := uint64(0x8080_0100_8080_8080), uint64(0x8080_0908_8080_8080) // bytes 0 and 1 of a word, then zeros (0x80)
	twoBytes := g.constant([4]int64{int64(even), int64(odd), int64(even), int64(odd)}).as("bytes 0 and 1 to bytes 4 and 5")
	g.note = "limbs"
	limb := make(element, 8)
	var below *value
	for j := range limb {
		v := top
		if j < 2 {
			v = g.sub(g.sar(s[j], 32), h[j])
		} else if j < 7 {
			v = g.add(g.sar(s[j], 32), g.sub(h[j-2], h[j]))
		}
		v.as("v%d", j)
		var raise [4]int64
		for l := range raise {
			natural(v.ranges[l])
			raise[l] = o.raise[l][j]
		}
		limb[j] = g.sixBytes(byteMask, s[j], v, twoBytes)
		if start.inLanes {
			if j > 0 {
				limb[j] = g.add(limb[j], g.shr(below, 16))
			}
		} else if j == 0 {
			limb[j] = g.add(limb[j], g.seed([4]int64{raise[0] << 48, raise[1] << 48, raise[2] << 48, raise[3] << 48}).as("raise[0]·2^48"))
		} else {
			limb[j] = g.add(limb[j], g.op("VPSHRDQ", 16, allLanes, nil, below, g.seed(raise).as("raise[%d]", j), // below >> 16 | raise << 48
				func(v, r span) span { return span{natural(v).lo>>16 + r.lo<<48, v.hi>>16 + r.lo<<48} }))
		}
		limb[j].as("limb %d", j)
		below = v
	}
	return limb
}

// chooseStarts puts h[0] and h[1] below zero and each other h[j] below h[j − 2], where bare has their ranges without
// starts; times384 checks the outcome. All starts and the raise add up to a multiple of p, by the weights given at
// starts384. The end checks the sum by these weights; TestProducts checks the weights, on products with each offset.
func chooseStarts(bare element, o offsets) *starts384 {
	k := new(starts384)
	power := func(c int64, i int) *big.Int { return new(big.Int).Lsh(big.NewInt(c), uint(48*i)) }
	apart := func(c int64, i, j int) *big.Int { return new(big.Int).Sub(power(c, i), power(c, j)) }
	for l := range 4 {
		var want [8]int64 // sixteenths of what is added to h[j], with 2^53 to spare, of which step 0 below takes up to 2^52
		for j := range want {
			want[j] = -(bare[j].ranges[l].hi + 1<<53) / 16
			if j > 1 {
				want[j] += want[j-2] + bare[j-2].ranges[l].lo/16
			}
		}
		want[6] &^= 1<<16 - 1 // so that z times it has no low 52 bits
		want[7] &^= 1<<16 - 1
		// fold384 adds top[i] to h[4 + i], and to h[i] middle or ten/16, −cross[i], −h[4 + i] and its share of
		// h[5 + i], h[6 + i].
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
		for bitsOf(rest, 0, 4) != 0 {
			rest.Add(rest, p384)
		}
		// It is added from the lowest bits up. Step j changes starts by t, which adds t·weight[j] = t·16·x^j·(…) and
		// leaves h as it is, but for a small change of h[0].
		x8 := new(big.Int).Sub(power(1, 8), p384)
		weight := []*big.Int{x8.Lsh(x8, 4), apart(16, 1, 5), apart(16, 2, 6), apart(16, 3, 7), power(16, 4), power(16, 5), power(16, 6), power(16, 7)}
		for j, w := range weight {
			t := bitsOf(rest, 48*j+4, 62)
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
			panic("the starts do not add up")
		}
	}
	return k
}

// twice384 has H three units up, and G two, so that G stays above u. H has to stay above s + t, which is at most 18·2^45.
// enter adds 4p to it, with about three to four units in each limb.
func twice384() twiceOffsets {
	return twiceOffsets{
		first:  raised384(0, 2, 0, 0),
		second: raised384(0, 0, 0, 3),
		state: func(k int) ranges {
			return ranges{fresh384(k), fresh384(k), fresh384(k), {19 << 45, 42 << 45}}
		},
		enter: func(g *graph, x element, lanes [4]int) (e element) {
			for k, bias := range multiple384(3) {
				var c [4]int64
				for l := range c {
					c[l] = bias * int64(lanes[l]/3)
				}
				e = append(e, g.add(x[k], g.constant(c).as("4p for H")))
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
