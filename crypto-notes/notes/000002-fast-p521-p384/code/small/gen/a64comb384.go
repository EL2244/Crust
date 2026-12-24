package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
	"strings"
)

// [k]G on P-384 for AArch64, by a comb of four tables (chapter 5) whose doubling is two sums (chapter 3). General
// registers multiply six words (full384.go), and beside them NEON multiplies pairs of elements (pairs384.go).
//
// Digits and sets are as in a64comb.go: set s has the digits from 96s on, in 12 columns of 8 teeth, and e_s is its point
// in a column. With A = e_0 + e_1 and B = e_2 + e_3, column 11 gives R = A + B, and each column below
// R ← U + V = 2R + A + B with U = R + A, V = R + B.
//
// No addition meets equal or opposite points. All are multiples of G, so the sum and the difference of two multiples
// must not be multiples of n. e_s is 2^(96s) times an odd number below 2^85 in size. R is the sum of four terms r_s, one
// from each set, and r_s is 2^(96s) times an odd number of at most (2^11 − 1)·(2^96 − 1)/(2^12 − 1) < 2^95. So all sums and
// differences are below 2^383 + 2^374 < n in size, but for the last U + V, which is K, from 1 to n − 1. They are not zero:
//   - e_0 ± e_1, A ± B, U − V = A − B and U + V are odd by e_0, and R ± B is odd by r_0;
//   - e_2 ± e_3 is an odd multiple of 2^192;
//   - in R ± A, so is r_2 + r_3, and all else is below 2^192 in size.
//
// In the note's proofs this is scheduleLarge_certified of Models/P384Adx/Schedule.lean, a model that does not depend on
// the processor, and Routines/A64/Base384/Top.lean has the theorem on the text.
//
// Points are added over a common denominator W: (x, y) stands for (x/W², y/W³). Let a level multiply W by Q = l·d, where
// d = xb − xa. Over the new W the line through a and b has the slope m and the midpoint (t, u), and meets the curve again
// in the opposite of a + b:
//
//	m = l·(yb − ya),  t = Q²·(xa + xb)/2,  u = Q³·(ya + yb)/2,  x = m² − 2t,  y = m·(x − t) + u.
//
// So columns below the highest are looked up negated. An entry is (x/2, v = y/2 + H), which saves the halving. In the
// note's catalogue the formulas are offset-first, offset-column-twin and pair-minus-sum. H is that of withH in full384.go.
const (
	rows384 = `
	eA, eB = v1 - v0, v3 - v2
	sA, sB = v0 + v1 - 2*H, v2 + v3 - 2*H`
	slopes384 = `
	mA, mB = lA*eA, lB*eB`
	sums384 = `
	tA, tB = (x0 + x1)*W2, (x2 + x3)*W2
	xA, xB = mA*mA - 2*tA, mB*mB - 2*tB
	yA, yB = sA*W3 + mA*(xA - tA), sB*W3 + mB*(xB - tB)`

	// Between the parts, (xU, yU) and (xV, yV) are −U and −V over W. begin384 takes A and B for U and V.
	// The halved abscissas make W a quarter of the product of the differences.
	begin384 = rows384 + `
	lB = x1 - x0
	lA = x3 - x2` + slopes384 + `
	W = lA*lB
	W2 = W*W
	W3 = W*W2` + sums384 + `
	xU = tight(xA)
	xV = tight(xB)
	yU = tight(yA)
	yV = tight(yB)`

	// column384 has two levels. The first gives R from −U and −V, and A and B beside it. The second gives the next −U and −V,
	// which share the products of R: for N = A, with m = (yR − yN)·b, the opposite of the m above, it has
	// x = m² − (xN + xR)·P² and y = m·(xR·P² − x) + yR·P³.
	column384 = rows384 + `
	d0 = x1 - x0
	d1 = x3 - x2
	g = d0*d1
	| d = xV - xU
	| Z = W*d
	lA, lB = d1*Z, d0*Z` + slopes384 + `
	| Q = g*d
	| mR = g*(yV - yU)
	| W = W*Q
	| Q2 = Q*Q
	| W2 = W*W
	| f0 = half(Q2)
	| tR = -f0*(xU + xV)
	| W3 = W*W2` + sums384 + `
	| f1 = Q*f0
	| xR = mR*mR + 2*tR
	| c := f1*(yU + yV)
	yR = mR*(xR + tR) + c
	| a ~ xA - xR
	| b ~ xB - xR
	| P = a*b
	mU, mV = (yR - yA)*b, (yR - yB)*a
	f = -P*P
	aF, bF = (xA + xR)*f, (xB + xR)*f
	| W = W*P
	| n = xR*f
	| P3 = -P*f
	mU ~ mU
	mV ~ mV
	G = yR*P3
	| xU = mU*mU + aF
	| xV = mV*mV + bF
	| yU = -mU*(xU + n) + G
	| yV = -mV*(xV + n) + G`

	// last384 gives U + V alone.
	last384 = `
	d = xV - xU
	e = yV - yU
	q = d*d
	| Z = W*d
	| c = half(q)
	| t = -c*(xU + xV)
	| u = d*(yU + yV)
	| X = e*e + 2*t
	| o := u*c
	Y = e*(X + t) + o`
)

// The frame: the state, other elements, words from lanes, and from {mem} on room for the lanes, K and the rows.
// Apple's prefetcher takes a stored word for an address by its upper half (chapter 13), and in limbs of 48
// bits and in carries that half is small. So {mem} is moved by four bytes while the lanes work, as in four384.go: the
// upper half of a word then has the low bits of a lane. TestComb384 looks at all words that are stored.
const combSpare384, combOut384, combLanes384, combRoom384 = 5 * 48, 22 * 48, 22*48 + 4*112, 2560

// A pair384 is two elements in eight vectors of limbs, which lie from at on.
type pair384 struct {
	at    int
	limbs [8]extent
}

// inLanes writes a line "a, b = x, y", whose two sides have one form. toWords says that general registers read the
// results, and again that lanes do.
func (m *lines384) inLanes(line formulaLine, toWords, again bool) (r record384) {
	s, _ := m.sides()
	require(len(line.names) == 2 && line.sign == "=" && !line.has("|"), "cannot write "+line.text)
	r.Line, r.pairs = line.text, map[string]*element384{}
	for _, name := range line.reads() {
		if x := m.now[name]; x != nil && x.pair != nil && r.pairs[name] == nil {
			r.pairs[name], r.Reads = x, append(r.Reads, fmt.Sprint(name, " lane ", x.lane, " ", *x.pair))
		} else if x != nil && x.pair == nil && !slices.Contains(r.names, name) {
			r.names, r.kinds, r.Reads = append(r.names, name), append(r.kinds, x.kind), append(r.Reads, fmt.Sprint(name, " ", x.kind, " ", x.at))
		}
	}
	// linear adds k times the pairs to x.
	linear := func(x []*planned, a, b []monomial) []*planned {
		require(len(a) == len(b), "the lanes differ")
		for i, t := range a {
			require(t.c == b[i].c && t.a == nil && b[i].a == nil && t.call+b[i].call == "", "the lanes differ")
			if t.name == "H" { // 2H = 2^128 + 2^96 − 2^32
				require(t.c == -2 && b[i].name == "H", "H comes twice")
				x[0], x[2] = s.add(x[0], s.power(32)), s.sub(s.sub(x[2], s.power(32)), s.ones(1))
				continue
			}
			y := m.limbs(s, t.name, b[i].name)
			if x == nil {
				require(t.c == 1, "a sum begins with an element")
				x = y
				continue
			}
			x = slices.Clone(x)
			for j := range y {
				for range max(t.c, -t.c) {
					x[j] = map[bool]func(a, b *planned) *planned{true: s.add, false: s.sub}[t.c > 0](x[j], y[j])
				}
			}
		}
		return x
	}
	of := func(x []*planned) factor { return func(i int) *planned { return x[i] } }
	var x []*planned
	a, b, n := line.terms(0), line.terms(1), 0
	for ; n < len(a) && a[n].a != nil; n++ { // products are added as sixteen words, before one fold
		require(n < len(b) && a[n].c == 1 && b[n].c == 1, "a multiple of a product")
		square := slices.Equal(namesOf(a[n].a), namesOf(a[n].b))
		require(square == slices.Equal(namesOf(b[n].a), namesOf(b[n].b)), "the lanes differ")
		var before factor
		if x != nil {
			before = s.park(x...)
		}
		u := linear(nil, a[n].a, b[n].a)
		v := u
		if !square {
			v = linear(nil, a[n].b, b[n].b)
		}
		x = s.pairWords384(of(u), of(v), square)
		for j := 0; before != nil && j < 16; j++ {
			x[j] = s.add(x[j], before(j))
		}
	}
	if x = linear(x, a[n:], b[n:]); n > 0 {
		x = s.fold384(x)
	}
	mark("lanes", line.text, x)
	p, out := &pair384{}, site{}
	if again {
		p.at = m.room(128)
		for j := range x {
			if p.limbs[j] = x[j].extent; n > 0 {
				x[j].within(sve384.fresh)
				p.limbs[j] = sve384.fresh
			}
			s.put(x[j], p.at+16*j)
		}
	}
	if toWords {
		out, m.frame.out = site{"sp", m.frame.out}, m.frame.out+112
		m.carried(s, x, out)
		r.kind = loose
	}
	for lane, name := range line.names {
		m.now[name] = &element384{kind: loose, pair: p, lane: lane, at: site{out.base, out.at + 8*lane}}
	}
	r.Writes = fmt.Sprint("pair ", *p, ", words ", out)
	return r
}

func namesOf(x []monomial) (names []string) {
	for _, t := range x {
		names = append(names, fmt.Sprint(t.c, t.call, " ", t.name, namesOf(t.a), namesOf(t.b)))
	}
	return names
}

// limbs loads a pair, or cuts two elements of six words at the bits 48i.
func (m *lines384) limbs(s *side, first, second string) (x []*planned) {
	a, b := m.now[first], m.now[second]
	require(a != nil && b != nil && a.pair == b.pair, first+" and "+second+" are no pair")
	if a.pair != nil {
		require(a.lane == 0 && b.lane == 1 && a.pair.at != 0, first+" and "+second+" are not kept in this order")
		for j, r := range a.pair.limbs {
			x = append(x, s.get(a.pair.at+16*j, r))
		}
		return x
	}
	var w []*planned
	for _, v := range []*element384{a, b}[:2-oneIf(a == b)] {
		require(v.kind != wide, "a wide value")
		v.loaded = true
		for k := range 3 {
			w = append(w, &planned{vector: true})
			m.add(&instr{text: fmt.Sprintf("ldr q@, [%s, #%d]", v.at.base, v.at.at+16*k), pipe: pipeLoad, out: w[len(w)-1:],
				places: []any{site{v.at.base, v.at.at + 16*k}, site{v.at.base, v.at.at + 16*k + 8}}})
		}
	}
	cut := func(x *planned) *planned {
		return s.op(pipeVector, true, unsigned(48), "and v@.16b, v@.16b, v@.16b", x, s.ones(48))
	}
	for k := 0; k < 6; k += 3 {
		word := func(i int) *planned { return s.zip((k+i)%2, w[(k+i)/2], w[len(w)-3+(k+i)/2]) }
		a, b, c := word(0), word(1), word(2)
		x = append(x, cut(a), cut(s.insert(s.down(a, 48), b, 16)), cut(s.insert(s.down(b, 32), c, 32)), s.down(c, 16))
		x[len(x)-1].extent = unsigned(48)
	}
	return x
}

// carried stores the pair as w + t·2^384, with six words w and t in [−1, 1]. t lies in the top bits of a word,
// above limb 7, which fills the rest of the upper half.
func (m *lines384) carried(s *side, x []*planned, out site) {
	value := between(0, 0)
	for j := range x {
		value = value.plus(x[j].up(48 * j))
	}
	value.within(extent{new(big.Int).Neg(prime384), sumOf(prime384, ones(384))}) // so w + t·δ has six words
	x = slices.Clone(x)
	for k := 1; k < 8; k++ {
		if x[k-1].lo.Sign() < 0 || x[k-1].hi.BitLen() > 48 {
			x[k] = s.addDown(x[k], x[k-1], 48)
		}
	}
	var w []*planned
	for k := 0; k < 8; k += 4 {
		w = append(w, s.insert(x[k], x[k+1], 48), s.insert(s.down(x[k+1], 16), x[k+2], 32), s.insert(s.down(x[k+2], 32), x[k+3], 16))
	}
	for j, v := range append(w, s.shl(x[7], 14)) {
		m.add(&instr{text: fmt.Sprintf("str q@, [sp, #%d]", out.at+16*j), pipe: pipeStore, in: []*planned{v},
			places: []any{site{"sp", out.at + 16*j}, site{"sp", out.at + 16*j + 8}}})
	}
}

// settled is w + t·δ, where −δ is p modulo 2^384.
func (m *lines384) settled(v *element384) func(int) fullWord {
	require(v.at.base != "", "not stored in words")
	m.cuts = append(m.cuts, len(m.list))
	load := func(j int) fullWord { return m.move("ld", site{"sp", v.at.at + 16*j}, nil, &planned{})[0].out[0] }
	t := m.shift("asr", load(6), 62)
	up := m.shift("lsl", t, 32)
	low := m.op("sub", t, up)
	next := m.put("add x@, x@, x@, asr #63", 1, up, low)
	sign := m.shift("asr", t, 63)
	w := make([]fullWord, 6)
	r := m.fits("add", 6, func(j int) fullWord { w[j] = load(j); return w[j] }, listOf(low, next, m.op("add", t, sign), sign, sign, sign))
	m.cuts = m.cuts[:len(m.cuts)-1]
	mark("top", fmt.Sprint(v.at.at), append(w, t))
	mark("loose", "", r)
	return listOf(r...)
}

func combStep384(f *file, piece, text, result string) {
	m := &lines384{home: map[string]site{}}
	m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd = combSpare384, combOut384, 16, combRoom384-16
	m.frame.out, m.frame.aligned = combOut384, combLanes384+8
	kinds := map[string]class{}
	for i, name := range strings.Fields("W xU yU xV yV") {
		m.home[name] = site{"sp", 48 * i}
	}
	for i, name := range strings.Fields(result) {
		m.home[name] = site{"{row}", 48 * i}
	}
	for i := range 4 * oneIf(result == "") {
		m.home[fmt.Sprint("x", i)], m.home[fmt.Sprint("v", i)], kinds[fmt.Sprint("v", i)] = site{"{row}", 96 * i}, site{"{row}", 96*i + 48}, withH
	}
	from := len(records384)
	f.line("Lcomb384_%s:", piece)
	m.write(f, text, kinds, 1, 28)
	f.line("Lcomb384_%s_end:", piece)
	for i := range records384[from:] {
		records384[from+i].Piece = "comb384_" + piece
	}
	require(m.frame.out <= combLanes384, "no room for words from lanes")
}

// entry384 is (x/2, y/2 + H) in words. The complement of the second is that of the opposite point.
func entry384(x, y *big.Int) (bytes, negate []byte) {
	half := func(x *big.Int) *big.Int {
		return new(big.Int).Rsh(sumOf(x, timesOf(prime384, big.NewInt(int64(x.Bit(0))))), 1)
	}
	bytes = append(sumOf(half(y), lift384).FillBytes(make([]byte, 48)), half(x).FillBytes(make([]byte, 48))...)
	slices.Reverse(bytes)
	return bytes, []byte{0, 0, 0, 255, 255, 255}
}

func a64Comb384() *a64Comb {
	return &a64Comb{name: "comb384", curve: elliptic.P384(), sets: [4]combSet{{8, 12, 0}, {8, 12, 96}, {8, 12, 192}, {8, 12, 288}},
		row: entry384, pieces: 6, turned: true, below: combLanes384, scalar: combRoom384, rows: combRoom384 + 80, kept: combRoom384 + 80 + 12*384}
}

// argued384 stops the generator unless the sets and n are as the argument at the top takes them.
func (c *a64Comb) argued384() {
	for s, set := range c.sets {
		require(set == combSet{8, 12, 96 * s}, "the argument is for another comb")
	}
	require(sumOf(power2(383), power2(374)).Cmp(c.curve.Params().N) < 0, "the argument is for another order")
}

func base384A64(f *file) {
	const symbol = "Lfastp384_core_base_a64h_v2_large"
	c := a64Comb384()
	c.argued384()
	unit(f, combNames, "R = [k]G for 1 ≤ k ≤ n − 1, as f(R, k): Jacobian, in six words, at most p.")
	c.enter(f, symbol)
	f.ops(fmt.Sprintf("add {row}, {scalar}, #%d", c.column(1)-c.scalar), fmt.Sprintf("add {row}, {row}, #%d", c.column(10)-c.rows), "add {mem}, {mem}, #4")
	combStep384(f, "begin", begin384, "")
	f.line("\t.p2align 5\nLcomb384_next:")
	f.op("sub {row}, {row}, #384")
	combStep384(f, "column", column384, "")
	f.ops("sub x0, {row}, {mem}", fmt.Sprintf("sub x0, x0, #%d", c.rows-4), "cbnz x0, Lcomb384_next", "sub {mem}, {mem}, #4",
		fmt.Sprintf("ldr {row}, [{mem}, #%d]", c.kept+16))
	combStep384(f, "last", last384, "X Y Z")
	f.op("b Lcomb384_end")
	c.leave(f, symbol, func() {})
}
