package main

import (
	"math/big"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// TWICE and STEP on P-384 in 512 bits. Four elements lie in four registers: the words 2l and 2l + 1 of register j are
// the limbs j and j + 4 of element l. So four products take half as many multiplications as in 256 bits, and the moves
// within a product stay inside 128 bits. x, z and units are those of ifma384.go.

// Sets of bytes, in each 128 bits: what the top and the carry into limb 4 take, and the place of z·top.
const wrapMask, zMask = 5<<8 | allLanes, 6<<8 | allLanes

// quadConstant is the constant for register j with x(l, k) in limb k of element l.
func quadConstant(g *graph, j int, x func(l, k int) int64) *value {
	return g.eight(func(l, h int) int64 { return x(l, j+4*h) })
}

func arrivesBoth(g *graph, r int, low, high ranges) *value {
	v := g.arrives(r, low)
	v.upper = high
	return v
}

// planes reads register j of the four elements from element i on behind base.
func planes(g *graph, base Register, i, j int, r func(k int) span) *value {
	x := g.above(g.four(at(stride*j+i, base), same(r(j).lo, r(j).hi)), at(stride*(j+4)+i, base), same(r(j+4).lo, r(j+4).hi))
	v := g.op("VPERMQ by", nothing, allLanes, nil, g.eight(func(l, h int) int64 { return int64(l + 4*h) }), x, unknown)
	v.ranges, v.upper = x.ranges, x.upper
	return v
}

func (g *graph) madd(high bool, sum, x, y *value) *value {
	if high {
		return g.mulHigh(sum, x, y)
	}
	return g.mulLow(sum, x, y)
}

func pairOf(g *graph, low, high int64) *value {
	return g.eight(func(_, h int) int64 { return []int64{low, high}[h] })
}

// lowBits adds the low 52 bits of x·z, which depend on the low 20 bits of x alone, in the halves where by has z.
func lowBits(g *graph, sum, x, by *value) *value {
	v := g.op("VPMADD52LUQ", nothing, allLanes, sum, x, by, unknown)
	for h := range 2 {
		for l := range 4 {
			v.half(h)[l] = plus(sum.half(h)[l], span{0, int64(oneIf(by.half(h)[l].hi != 0)) * (1<<52 - 1)})
		}
	}
	return v
}

// quadTimes returns the words s and h of fold384, j beside j + 4, on top of seed(l, column). A limb of a in both halves
// times register j of b gives a column beside the one four above. u[k] sums those for the columns k and k + 4; for
// 4 ≤ k < 8 the other way round. z·(h[5] − h[7]) is added here, so that limb 7 leaves a short carry.
func quadTimes(g *graph, a, b element, seed func(l, column int) int64) (c element) {
	sum := func(x *value, high, k int) *value {
		for i := range 8 {
			if j := k - high - i; 0 <= j && j < 4 {
				right := b[j]
				if k/4 == 1 {
					right = g.halves(b[j], 1, b[j], 0)
				}
				x = g.madd(high == 1, x, g.halves(a[i%4], i/4, a[i%4], i/4), right)
			}
		}
		return x
	}
	start := func(k int, over int64) *value {
		x := g.eight(func(l, h int) int64 {
			s := seed(l, k+4*h)
			if k/4 == 1 || k == 11 { // each column once; the high halves of column 15 are a factor below
				s = seed(l, 11) * int64(oneIf(k == 7 && h == 0))
			}
			require(s%over == 0, "a seed is not a multiple of 16")
			return s / over
		})
		if len(x.words) == 1 && x.words[0] == 0 {
			return g.zero()
		}
		return x
	}
	apart := func(k int) bool { return k/4 == 1 || k == 3 }
	column := func(k int, high, low *value) *value {
		if apart(k) {
			return g.add(sum(low, 0, k), g.shl(high, 4))
		}
		return sum(g.shl(high, 4), 0, k)
	}
	u := make(element, 12)
	last := sum(start(11, 16), 1, 11)
	u[11] = g.shl(last, 4)
	for k := 10; k > 7; k-- {
		u[k] = column(k, sum(start(k, 16), 1, k), g.zero())
	}
	h6, h7 := g.halves(u[10], 1, nil, 0), g.halves(last, 1, nil, 0) // h7 over 16
	d7 := g.sub(u[9], u[11])
	z, both := g.constant(all(1<<32)), g.constant(all(16<<32+16))
	u[7] = column(7, sum(start(7, 16), 1, 7), g.zero())
	u[6] = column(6, sum(g.mulHigh(start(6, 16), h7, both), 1, 6), g.zero())
	u[5] = column(5, sum(g.sar(h6, 20), 1, 5), g.mulLow(start(5, 1), h7, both))
	u[4] = column(4, g.add(sum(start(4, 16), 1, 4), g.sar(g.halves(d7, 1, nil, 0), 20)), lowBits(g, h6, h6, z))
	u[3] = lowBits(g, column(3, sum(start(3, 16), 1, 3), g.zero()), d7, pairOf(g, 0, 1<<32))
	for k := 2; k > 0; k-- {
		u[k] = column(k, sum(start(k, 16), 1, k), g.zero())
	}
	u[0] = sum(start(0, 1), 0, 0)
	for k, x := range u {
		x.as("u[%d]", k)
	}
	for j := range 4 {
		c = append(c, g.add(g.add(u[j], u[8+j]), u[4+j]).as("s[%d]", j))
	}
	for j := range 4 {
		c = append(c, g.addIn(lowHalf, u[8+j], u[8+j], u[4+j]).as("h[%d]", j))
	}
	return c
}

// down is what the seeds take from h[j], so that no v is negative; lift keeps limb 0 above z·top, and spare v[7] above zero.
// h[0] gets back what it takes over from h[6].
func down(j int) int64 { return int64(j/2+1-4*oneIf(j == 0)) * downStep }

var downStep, quadLift, quadSpare, raisedB int64 = 1 << 58, 1 << 46, 1 << 29, 3

// owed is minus what the constants of quadCarry add, modulo p.
func owed(raise int64) *big.Int {
	x := new(big.Int).Lsh(big.NewInt(quadSpare), 7*48+32)
	x.Add(x, big.NewInt(quadLift))
	for k := range uint(8) {
		x.Add(x, new(big.Int).Lsh(big.NewInt(raise), 48*k+48))
	}
	return x.Neg(x)
}

// quadSeeds has the seeds for a product that quadCarry takes as it is.
func quadSeeds(raise [4]int64) func(l, column int) int64 {
	return func(l, column int) int64 {
		if column > 7 {
			return -down(column-8) * int64(oneIf(column < 15))
		}
		rest := owed(raise[l])
		for j := range uint(7) {
			rest.Add(rest, new(big.Int).Lsh(big.NewInt(down(int(j))), 48*(8+j)))
		}
		rest.Mod(rest, p384)
		if column == 0 {
			return bitsOf(rest, 0, 52)
		}
		return bitsOf(rest, 48*column+4, 48) << 4
	}
}

// quadCarry cuts limbs as times384 does, with raise units on each. The carry out of limb 7, top, returns as (1 − z)·top
// in limb 0 and (1 + z)·top in limb 2. Unless the product was seeded, starts keep each v from being negative.
func quadCarry(g *graph, c element, raise [4]int64, seeded bool) (e element) {
	var under [4]int64 // taken from limb 0 with z·top
	starts := func(l, k int) int64 { return quadSpare * int64(oneIf(k == 7)) }
	if !seeded {
		var rests [4]*big.Int
		for l := range rests {
			rest := owed(raise[l])
			for k := range uint(7) {
				rest.Sub(rest, new(big.Int).Lsh(big.NewInt(1), 48*k+32+59))
			}
			rest.Mod(rest, p384)
			under[l] = -bitsOf(rest, 0, 32) & (1<<32 - 1)
			rests[l] = rest.Add(rest, big.NewInt(under[l]))
		}
		starts = func(l, k int) int64 {
			return []int64{1 << 59, quadSpare}[oneIf(k == 7)] + bitsOf(rests[l], 32+48*k, 48)
		}
	}
	const none = ^0x7f7f7f7f7f7f7f7f // all bytes 0x80
	twoBytes := pairOf(g, none&^(0xffff<<32)|0x0100<<32, none&^(0xffff<<32)|0x0908<<32)
	s, h := c[:4], c[4:]
	var v element
	for j := range 4 {
		below := h[(j+2)%4]
		if j < 2 {
			below = g.halves(g.zero(), 0, below, 0)
		}
		x, start := g.add(s[j], below), quadConstant(g, j, starts)
		var d *value
		switch {
		case seeded && j < 3:
			d = g.sub(below, h[j])
		case seeded:
			d = g.subIn(lowHalf, start, below, h[j])
		case j < 3:
			d = g.add(g.sub(start, h[j]), below)
		default:
			d = g.addIn(lowHalf, start, start, g.sub(below, h[j]))
		}
		v = append(v, g.add(g.sar(x, 32), d).as("v[%d]", j))
		e = append(e, g.sixBytes(byteMask, x, v[j], twoBytes))
	}
	for j := range 3 {
		up := g.constant(raise)
		e[j+1] = g.add(e[j+1], g.op("VPSHRDQ", 16, allLanes, nil, v[j], up, func(v, r span) span {
			return span{natural(v).lo>>16 + r.lo<<48, v.hi>>16 + r.lo<<48}
		}))
	}
	// top is bytes 10 and 11 of v[3], the carry into limb 4 bytes 2 to 7.
	moved := func(mask int, old *value, low, high int64, r func(l int, top, carry span) (span, span)) *value {
		x := g.op("VPSHUFB", nothing, mask, old, v[3], pairOf(g, low, high), unknown)
		for l := range 4 {
			top, carry := natural(v[3].upper[l]), natural(v[3].ranges[l])
			require(top.hi < 1<<32, "top leaves 16 bits")
			x.ranges[l], x.upper[l] = r(l, span{top.lo >> 16, top.hi >> 16}, span{carry.lo >> 16, carry.hi >> 16})
		}
		return x
	}
	require(quadLift%(1<<16) == 0, "top would meet the lift")
	times := func(s span, n int64) span { return span{s.lo * n, s.hi * n} }
	in := moved(wrapMask, g.eight(func(l, h int) int64 { return raise[l]<<48 + quadLift*int64(1-h) }), 0x0b0a, 0x070605040302,
		func(l int, top, carry span) (span, span) {
			return plus(top, span{raise[l]<<48 + quadLift, raise[l]<<48 + quadLift}), plus(carry, span{raise[l] << 48, raise[l] << 48})
		})
	const at4 = none&^(0xffff<<32) | 0x0b0a<<32
	var out *value
	less := func(l int, top, _ span) (span, span) {
		return plus(times(top, 1<<32), span{under[l], under[l]}), span{}
	}
	if seeded {
		out = moved(allLanes, nil, at4, none, less)
	} else {
		out = moved(zMask, g.eight(func(l, h int) int64 { return under[l] * int64(1-h) }), at4, none, less)
	}
	e[0] = g.add(e[0], g.sub(in, out))
	e[2] = g.add(e[2], moved(allLanes, nil, at4&^0xffff|0x0b0a, none, func(_ int, top, _ span) (span, span) {
		return times(top, 1<<32+1), span{}
	}))
	for j, x := range e {
		x.as("limbs %d and %d", j, j+4)
	}
	return e
}

// quadTwice is TWICE on the state (s, K, H, eta), for K = H − t. K is held two units up and H four.
func quadTwice(f *file) {
	const carried = 12
	g, set := halvedGraph(), new(maskSet)
	first, second := [4]int64{2, 0, 0, 4}, [4]int64{0, 2, 4, 0}
	within4 := func(raise [4]int64) (r ranges) {
		for l := range r {
			r[l] = span{raise[l] << 48, raise[l]<<48 + 11<<45}
		}
		return r
	}
	state := within4(second)
	var c element
	for j := range 4 { // (s, eta, t, H) comes in
		x := planes(g, RDI, 4, j, ifma384.fresh)
		y := g.pick(x, [4]int64{0, 3, 3, 1})
		c = append(c, g.subIn(lane1, y, y, g.pick(x, all(2))))
	}
	for j, x := range quadCarry(g, append(c, g.zero(), g.zero(), g.zero(), g.zero()), second, false) {
		within(element{x, &value{ranges: x.upper}}, func(int) ranges { return state })
		g.leave(x, carried+j)
	}
	g.flush(f, set)
	*set = maskSet{byteMask, lowHalf, wrapMask, lane1 | lane2 | lane3, lane0 | lane1 | lane2, lane1}
	for k, mask := range *set {
		loadMask(f, k, mask)
	}
	f.onLine("loop")
	f.timed(f.unit, registersFrom(carried, 4), func() {
		var r, left, right element
		for j := range 4 {
			r = append(r, arrivesBoth(g, carried+j, state, state))
		}
		g.note = "(s, e, w, t)·(e, e, w, t)"
		for _, x := range r {
			y := g.sub(g.pick(x, [4]int64{1, 1, 2, 2}), g.pick(x, [4]int64{0, 0, 0, 1}))
			left, right = append(left, g.blend(lane1|lane2|lane3, x, y)), append(right, y)
		}
		q := quadCarry(g, quadTimes(g, right, left, quadSeeds(first)), first, true)
		g.note = "(ee, tt − F, tt, eta)·(G, F, F, F)"
		left, right = nil, nil
		for j, x := range q {
			G := g.pick(x, all(0))
			y := g.subIn(lane1|lane2|lane3, G, G, g.pick(x, all(2)))
			l := g.op("VSHUFI64X2", 1|3<<2|3<<4|3<<6, lane0|lane1|lane2, r[j], x, x, unknown)
			for i, from := range []int{1, 3, 3} {
				l.ranges[i], l.upper[i] = x.ranges[from], x.upper[from]
			}
			left, right = append(left, g.subIn(lane1, l, l, y)), append(right, y)
		}
		for j, x := range quadCarry(g, quadTimes(g, right, left, quadSeeds(second)), second, true) {
			within(element{x, &value{ranges: x.upper}}, func(int) ranges { return state })
			g.leave(x, carried+j)
		}
		g.flush(f, set)
	})
	f.DECQ(R10)
	f.JNE(f.to("loop"))
	for j := range 4 {
		x := arrivesBoth(g, carried+j, state, state)
		y := g.pick(x, [4]int64{0, 3, 2, 2})
		g.leave(g.subIn(lane2, y, y, g.pick(x, all(1))), j)
	}
	g.flush(f, set)
	f.VMOVDQU64(wideWords([]uint64{0, 2, 4, 6, 1, 3, 5, 7}), Z31)
	for j := range 4 {
		f.VPERMQ(z(j), Z31, z(j))
		f.VMOVDQU(y(j), at(stride*j+4, RDI))
		f.VEXTRACTI64X4(imm8(1), z(j), at(stride*(j+4)+4, RDI))
	}
	f.note("a sum with zero carries the state")
	f.VPXOR(X0, X0, X0)
	for k := range 8 {
		f.VMOVDQU(Y0, at(stride*k+8, RDI))
	}
	f.ADDQ(imm8(32), RDI)
	f.MOVQ(RDI, RSI)
	f.LEAQ(byteAt(32, RDI), RDX)
	f.MOVL(I32(4), ECX)
	f.XORL(EBX, EBX)
	f.JMP(unitAt("ifma384sum"))
}

// quadStep is STEP with the rounds of stepUnit, but all sums are made after the carry. The state is (e, x·z, w, b), with
// b three units up, and beside it the results of round 3, of which D completes X.
func quadStep(f *file) {
	const carried = 12
	g, set, room := halvedGraph(), new(maskSet), 0
	raised := [4]int64{0, 0, 0, raisedB}
	var state, plain ranges
	for l := range state {
		state[l], plain[l] = span{raised[l] << 48, raised[l]<<48 + 11<<45}, span{0, 11 << 45}
	}
	slot := func(i, j int) Mem { return at(stride*((4*i+j)%8)+(4*i+j)/8*8, R9) }
	each := func(x func(j int) *value) (e element) {
		for j := range 4 {
			e = append(e, x(j))
		}
		return e
	}
	keep := func(e element) element { // in memory
		room = room%5 + 1
		return each(func(j int) *value {
			g.store(e[j], slot(room, j))
			return g.whole(slot(room, j), e[j].ranges, e[j].upper)
		})
	}
	// into sets the lanes in mask to those of x that from names.
	into := func(mask int, old, x *value, from [4]int64) *value {
		v := g.op("VSHUFI64X2", int(from[0]|from[1]<<2|from[2]<<4|from[3]<<6), mask, old, x, x, unknown)
		for l := range from {
			if has(mask, l) {
				v.ranges[l], v.upper[l] = x.ranges[from[l]], x.upper[from[l]]
			}
		}
		return v
	}
	// column sets the lanes in mask to word i of the two behind base.
	column := func(mask int, old *value, base Register, i, j int, s span) *value {
		low, high := g.pair(at(stride*j, base), same(s.lo, s.hi)), g.pair(at(stride*(j+4), base), same(s.lo, s.hi))
		return g.op([]string{"VPUNPCKLQDQ", "VPUNPCKHQDQ"}[i], nothing, mask, old, low, high, func(a, _ span) span { return a })
	}
	times := func(note string, a, b element, raise [4]int64) element {
		g.note = note
		return quadCarry(g, quadTimes(g, a, b, quadSeeds(raise)), raise, true)
	}
	bias := func(n int64, lanes [4]int64) func(j int) *value {
		return func(j int) *value {
			return quadConstant(g, j, func(l, k int) int64 { return lanes[l] * multiple384(n)[k] })
		}
	}
	wide := func(k int) span { return span{0, ifma384.fresh(k).hi + ifma384.slack[1]} }
	entry := each(func(j int) *value { return planes(g, R9, 16, j, wide) })
	third := each(func(j int) *value { return g.blend(lane3, g.zero(), planes(g, R9, 12, j, ifma384.fresh)) })
	for j, x := range quadCarry(g, append(entry, g.zero(), g.zero(), g.zero(), g.zero()), raised, false) {
		within(element{x, &value{ranges: x.upper}}, func(int) ranges { return state })
		g.leave(x, carried+j)
		g.leave(third[j], j)
	}
	g.flush(f, set)
	for j := range 4 {
		f.VMOVDQU64(z(j), slot(0, j))
	}
	f.onLine("loop")
	*set = nil
	f.timed(f.unit, registersFrom(carried, 4), func() {
		s := each(func(j int) *value { return arrivesBoth(g, carried+j, state, state) })
		p3 := each(func(j int) *value { return g.whole(slot(0, j), plain, plain) })
		X := each(func(j int) *value { return g.add(s[j], g.pick(p3[j], all(0))) }) // in lane 1
		ehe := each(func(j int) *value {
			x := g.pick(s[j], [4]int64{0, 3, 0, 0})
			return g.subIn(lane1, x, x, X[j])
		})
		nhm := each(func(j int) *value {
			m := g.sub(bias(4, all(1))(j), column(allLanes, nil, R13, 1, j, ifma384.loose(j)))
			return g.blend(lane1, column(lane0, m, R13, 0, j, ifma384.loose(j)), ehe[j])
		})
		hH := keep(each(func(j int) *value { // (_, H, h, _)
			x := g.pick(ehe[j], all(1))
			return g.addIn(lane1, x, x, g.add(X[j], g.add(X[j], X[j])))
		}))
		ww := keep(each(func(j int) *value { // (−w, 0, w, 0)
			x := g.blend(lane0|lane2, g.zero(), g.pick(s[j], all(2)))
			return g.subIn(lane0, x, bias(3, all(1))(j), x)
		}))
		e := keep(s)
		p0 := times("round 0: (n, h, −m)·(e, h, e)", ehe, nhm, [4]int64{})
		rIM := each(func(j int) *value {
			x := g.shlEach(g.add(p0[j], ww[j]), [4]int64{0, 2, 1, 0})
			return g.subIn(lane0, x, x, g.pick(p0[j], all(2)))
		})
		rHh := each(func(j int) *value { return g.blend(lane0, hH[j], rIM[j]) })
		p1 := times("round 1: (r, I, M)·(r, H, h)", rIM, rHh, [4]int64{2, 0, 0, 0})
		rIM = keep(rIM)
		EEd := each(func(j int) *value {
			x := g.pick(p1[j], [4]int64{0, 0, 2, 2})
			return g.subIn(lane0|lane1, x, x, g.pick(p1[j], all(1)))
		})
		rEI := each(func(j int) *value { return g.blend(lane1, g.pick(rIM[j], [4]int64{0, 0, 1, 0}), EEd[j]) })
		p2 := times("round 2: (E, E, d)·(r, E, I)", EEd, rEI, [4]int64{})
		dEM := keep(each(func(j int) *value { return g.blend(lane2, g.pick(EEd[j], [4]int64{2, 0, 0, 0}), rIM[j]) }))
		KEj := each(func(j int) *value { // (K, EE, j, z)
			x := g.blend(lane3, p2[j], p3[j])
			x = g.addIn(lane0, x, x, p2[j])
			return g.addIn(lane0|lane2, x, x, g.pick(p2[j], [4]int64{2, 0, 0, 0}))
		})
		dEMEE := each(func(j int) *value { return into(lane3, dEM[j], p2[j], all(1)) })
		p3 = times("round 3: (K, EE, j, z)·(d, E, M, EE)", dEMEE, KEj, [4]int64{})
		EE := keep(each(func(j int) *value { return g.pick(p2[j], all(1)) }))
		exKv := keep(each(func(j int) *value {
			x := into(lane2, e[j], KEj[j], all(0))
			return column(lane3, column(lane1, x, R11, 1, j, ifma384.fresh(j)), R11, 0, j, ifma384.fresh(j))
		}))
		right := each(func(j int) *value {
			g.store(p3[j], slot(0, j))
			within(element{p3[j], &value{ranges: p3[j].upper}}, func(int) ranges { return plain })
			x := g.pick(p3[j], [4]int64{1, 3, 2, 3})
			return g.addIn(lane2, x, x, EE[j])
		})
		for j, x := range times("round 4: (e, x, K, v)·(EEE, z, jM + EE, z)", right, exKv, raised) {
			within(element{x, &value{ranges: x.upper}}, func(int) ranges { return state })
			g.leave(x, carried+j)
		}
		g.flush(f, set)
	})
	f.SUBQ(imm8(8), R11)
	f.SUBQ(imm8(8), R13)
	f.DECQ(R10)
	f.JNE(f.to("loop"))
	for j := range 4 {
		x, y := arrivesBoth(g, carried+j, state, state), g.whole(slot(0, j), plain, plain)
		g.leave(y, j)
		g.leave(g.addIn(lane1, x, x, g.pick(y, all(0))), 4+j)
	}
	g.flush(f, set)
	f.VMOVDQU64(wideWords([]uint64{0, 2, 4, 6, 1, 3, 5, 7}), Z31)
	for n := range 8 {
		f.VPERMQ(z(n), Z31, z(n))
		f.VMOVDQU(y(n), at(stride*(n%4)+12+n/4*4, R9))
		f.VEXTRACTI64X4(imm8(1), z(n), at(stride*(n%4+4)+12+n/4*4, R9))
	}
	f.note("a sum with zero carries the results")
	f.VPXOR(X0, X0, X0)
	for k := range 8 {
		f.VMOVDQU64(Z0, at(stride*k, R9))
	}
	f.LEAQ(at(12, R9), RDI)
	f.MOVQ(R9, RDX)
	f.MOVL(I32(8), ECX)
	f.MOVQ(RDI, RSI)
	f.XORL(EBX, EBX)
	f.JMP(unitAt("ifma384sum"))
}
