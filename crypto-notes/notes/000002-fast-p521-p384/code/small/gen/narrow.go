package main

import (
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The field "ifma128" is ifma on registers of 128 bits: the same memory, tables and programs, two elements at a time.
// Ice Lake turns its wider units off after 0.7 ms without use, and code that needs them then runs at a fifth of its speed
// for 0.12 ms (chapter 11). Units whose lanes do not mix are written again with two lanes. TWICE and STEP make their
// products in pairs.
func (p *ifmaField) writeNarrow(f *file) {
	q := *p
	q.name, q.hot, q.squares = narrowName(p.name), false, true
	q.results, q.shapes = map[string][]int{}, map[string][]string{}
	p, lanes = &q, 2
	as := func(unit string) { f.begin(p.name+unit, "As "+unit+" of gen/ifma.go, in 128 bits.") }
	as("set")
	p.set(f)
	as("get")
	p.get(f)
	for _, square := range []bool{false, true} {
		text, contract := p.shared(f, square)
		f.begin(p.routine(square), contract...)
		f.line("%s", text)
	}
	as("sqr")
	p.sqr(f)
	halved := func(unit string, write func()) { // BX has the step for four lanes
		as(unit)
		f.SHRQ(imm8(1), RBX)
		write()
	}
	halved("mul", func() { p.mul(f) })
	as("sum")
	p.sum(f)
	halved("move", func() { movePlanes(f, p.limbs()) })
	as("scan")
	scanPlanes(f, p.negation)
	f.begin(p.name+"twice", "TWICE, as fastp_plane_double in c/formulas.c, in pairs (twicePairs). CX counts.")
	p.twicePairs(f)
	f.begin(p.name+"step", "STEP, as fastp_step in c/formulas.c, in pairs (stepPairs). R9 points to d, R10 counts, R11 and R13 run along the columns.")
	p.stepPairs(f)
	halved("chord", func() {
		chordOperands(f)
		p.chordUnit(f)
		f.RET()
	})
	lanes = 4
}

func narrowName(name string) string { return "ifma128" + name[4:] }

// twicePairs doubles in four calls, two of them squares: (u, tt) = (w, t)², (G, eta) = (e, F)·(s, eta) with the F of the
// turn before, (ee, t) = (e, F)² and (s, H) = (G, F)·(ee, tt). So F starts as 1, and eta takes the last F at the end. The
// offsets are those of twiceUnit, value by value. Vector v holds a pair in its first two lanes.
func (p *ifmaField) twicePairs(f *file) {
	const state, zeros = 1, 2
	w := p.newLoop(f, RDI, twiceRoom, "", "s eta t H")
	g := w.g
	ut, Ge, et, sH, eF, wt := w.pair(0, "u tt"), w.pair(2, "G eta"), w.pair(8, "ee t"), w.pair(10, "s H"), w.pair(12, "e F"), w.pair(14, "w t")
	both, one, put := (*couple).both, (*couple).one, (*couple).put
	times := func(x *couple, a, b element, o offsets) { put(x, p.carry(g, w.times(a, b, o), o)) }
	held := func(i, j int) func(k int) ranges {
		return func(k int) ranges { s := p.twice.state(k); return ranges{s[i], s[j], s[i], s[j]} }
	}
	move := w.move
	w.body.note("s, eta, t and H to their pairs, and F = 1")
	for i, to := range []int{sH.at, Ge.at + 1, et.at + 1, sH.at + 1} {
		move(4*state+i, to)
	}
	for _, lanes := range []struct {
		*couple
		are [4]int
	}{{sH, [4]int{0, 3, 0, 3}}, {Ge, [4]int{1, 1, 1, 1}}, {et, [4]int{2, 2, 2, 2}}} {
		lanes.ranges = p.allFresh
		entered := p.twice.enter(g, w.each(lanes.both), lanes.are)
		within(entered, held(lanes.are[0], lanes.are[1]))
		lanes.put(entered)
		g.emit(w.body, &w.masks)
	}
	w.body.VPXOR(X0, X0, X0)
	for k := range p.limbs() {
		w.body.VMOVQ(X0, eF.address(k).Offset(8))
	}
	w.body.MOVQ(I32(1), eF.address(p.limb[0]).Offset(8))

	first, second := p.twice.first, p.twice.second
	var F func(k int) ranges
	turn := func() {
		sH.ranges, Ge.ranges, et.ranges, eF.ranges = held(0, 3), held(1, 1), held(2, 2), F
		a := w.each(func(k int) *value { return g.subIn(even, both(et, k), one(sH, 1, k), both(sH, k)) })
		put(wt, a)
		times(ut, a, a, of(first, 2, first, 3))
		a = w.each(func(k int) *value { return g.subIn(even, both(eF, k), both(wt, k), one(wt, 1, k)) })
		b := w.each(func(k int) *value { return g.blend(odd, both(sH, k), both(Ge, k)) })
		put(eF, a)
		times(Ge, a, b, of(first, 1, second, 1))
		a = w.each(func(k int) *value { return g.subIn(odd, both(eF, k), one(Ge, 0, k), one(ut, 0, k)) })
		put(eF, a)
		times(et, a, a, of(first, 0, second, 2))
		a = w.each(func(k int) *value { return g.blend(odd, both(Ge, k), both(eF, k)) })
		times(sH, a, w.each(func(k int) *value { return g.blend(odd, both(et, k), both(ut, k)) }), of(second, 0, second, 3))
		for x, want := range map[*couple]func(k int) ranges{sH: held(0, 3), Ge: held(1, 1), et: held(2, 2), eF: F} {
			for k := range p.limbs() {
				for l := oneIf(x != sH); l < 2; l++ {
					r, s := x.ranges(k)[l], want(k)[l]
					require(s.lo <= r.lo && r.hi <= s.hi, "a turn leaves its ranges")
				}
			}
		}
		g.emit(w.body, &w.masks)
	}
	F = func(k int) ranges { // no more than G
		i := slices.Index(p.limb, k)
		return same(0, p.fresh(k).hi+first.raise[1][k]<<(p.at[i+1]-p.at[i])+1<<15)
	}
	w.body.onLine("loop")
	w.body.timed(w.body.unit, nil, turn)
	w.body.DECQ(RCX)
	w.body.JNE(f.to("loop"))
	eF.ranges, Ge.ranges = F, held(1, 1)
	g.note = "the last F"
	times(Ge, w.each(func(k int) *value { return one(eF, 1, k) }), w.each(func(k int) *value { return one(Ge, 1, k) }), of(second, 1, second, 1))
	g.emit(w.body, &w.masks)
	for i, from := range []int{sH.at, Ge.at + 1, et.at + 1, sH.at + 1} {
		move(from, 4*state+i)
	}
	w.masks.set(f)
	f.line("%s", strings.TrimSuffix(w.body.String(), "\n"))
	p.carryState(f, w.address(zeros, 0, 0))
}

// A couple is two elements side by side. Lanes 2 and 3 do not exist: they repeat the others, so that the checks hold.
type couple struct {
	w      *loopWriter
	at     int // elements behind d
	names  string
	ranges func(k int) ranges
}

func (w *loopWriter) pair(at int, names string) *couple {
	require(at+2 <= w.room, "elements behind d")
	return &couple{w, at, names, nil}
}

func (x *couple) address(k int) Mem { return at(stride*k+x.at, x.w.base) }
func (x *couple) both(k int) *value {
	return x.w.g.load(x.address(k), x.ranges(k)).as("(%s)[%d]", x.names, k)
}
func (x *couple) one(lane, k int) *value {
	return x.w.g.spread(x.address(k).Offset(8*lane), x.ranges(k)[lane]).as("%s[%d]", strings.Fields(x.names)[lane], k)
}
func (x *couple) put(e element) {
	for _, k := range x.w.order {
		x.w.g.store(e[k], x.address(k)).as("(%s)[%d]", x.names, k)
	}
	x.ranges = func(k int) ranges { return e[k].ranges }
}

// of takes the offsets of a pair from lane i of a and lane j of b.
func of(a offsets, i int, b offsets, j int) offsets {
	return offsets{raise: [4][11]int64{a.raise[i], b.raise[j], a.raise[i], b.raise[j]}, lift: [4]int64{a.lift[i], b.lift[j], a.lift[i], b.lift[j]}}
}

// move copies an element.
func (w *loopWriter) move(from, to int) {
	for k := range w.limbs() {
		w.body.VMOVQ(at(stride*k+from, w.base), X0)
		w.body.VMOVQ(X0, at(stride*k+to, w.base))
	}
}

// swap exchanges the lanes of a pair.
func (g *graph) swap(a *value) *value {
	r := a.ranges
	return g.write(&value{op: "VPSHUFD", imm: 0x4e, mask: allLanes, in: []*value{a}, ranges: ranges{r[1], r[0], r[3], r[2]}})
}

// stepPairs makes the products of stepUnit in nine calls, two of them squares:
//
//	(n, −m)·(e, e)      N = w − m·e, (r, M) = (n·e − N, 2N)    (j, z)·(M, EE)            (jM, z)
//	(r, h)²             (rr, I) = (r², 4h²), for h = b − X     (K, EE)·(d, E)            (D, EEE)
//	(−I, M)·(H, h)      (E, d) = (rr − I·H, M·h), H = b + 2X   (e, K)·(EEE, jM + EE)     (e, w)
//	(r, d)·(E, I)       (K, j) = (2r·E + d·I, r·E + d·I)       (v, x)·(z, z)             (b, X) = (v·z, x·z + D)
//	(E, E)²             EE
func (p *ifmaField) stepPairs(f *file) {
	w := p.newLoop(f, R9, stepRoom)
	g := w.g
	rM, rI, Ed, Kj, EE, DE := w.pair(0, "r M"), w.pair(2, "rr I"), w.pair(4, "E d"), w.pair(6, "K j"), w.pair(8, "EE EE"), w.pair(10, "D EEE")
	jz, ew, bX, Hh := w.pair(14, "jM z"), w.pair(20, "e w"), w.pair(22, "b X"), w.pair(24, "H h")
	const state = 16 // (e, X, w, b) as callers have them; z is in its place
	places := []int{ew.at, bX.at + 1, ew.at + 1, bX.at}
	for i, to := range places {
		w.move(state+i, to)
	}
	withX := func(k int) ranges {
		s := p.allFresh(k)
		s[1].hi += p.slack[1]
		s[3] = s[1]
		return s
	}
	ew.ranges, jz.ranges, bX.ranges = p.allFresh, p.allFresh, withX
	times := func(x *couple, a, b element, o offsets, sums func(c *value, k int) *value) {
		g.note = "(" + x.names + ")"
		if !slices.Equal(a, b) {
			b = p.raised(g, b)
		}
		c := w.times(a, b, o)
		x.put(p.carry(g, w.each(func(k int) *value { return sums(c[k], k) }), o))
	}
	plain := func(c *value, _ int) *value { return c }
	blend := func(a, b func(k int) *value) element {
		return w.each(func(k int) *value { return g.blend(odd, a(k), b(k)) })
	}
	lane := func(x *couple, l int) func(k int) *value { return func(k int) *value { return x.one(l, k) } }
	negated := func(mask int, x func(k int) *value) func(k int) *value { // in some lanes
		bias := p.bias(func(k int) int64 { return x(k).ranges[mask/odd].hi })
		return func(k int) *value { return g.subIn(mask, x(k), g.constant(all(bias[k])).as("a bias"), x(k)) }
	}
	// The columns are read sixteen bytes at a time, since the address steps (x86.go, Granite Rapids).
	columns := func(name string, base Register, i int, s func(k int) ranges) func(k int) *value {
		return func(k int) *value { return g.load(at(stride*k+i, base), s(k)).as("%s[%d]", name, k) }
	}
	w.body.onLine("loop")
	w.body.timed(w.body.unit, nil, func() {
		times(rM, w.each(negated(odd, columns("(n m)", R13, 0, p.allLoose))), w.each(lane(ew, 0)), of(p.step[0], 0, p.step[0], 2),
			func(c *value, k int) *value {
				c = g.addIn(odd, c, c, ew.both(k)) // N
				c = g.subIn(even, c, c, g.swap(c))
				return g.addIn(odd, c, c, c)
			})
		forH := p.bias(func(k int) int64 { return withX(k)[1].hi })
		Hh.put(w.each(func(k int) *value {
			x := g.addIn(odd, bX.both(k), bX.one(0, k), g.constant(all(forH[k])).as("a bias for h"))
			x = g.subIn(odd, x, x, bX.both(k))
			x = g.addIn(even, x, x, bX.one(1, k))
			return g.addIn(even, x, x, bX.one(1, k))
		}))
		a := blend(rM.both, Hh.both)
		times(rI, a, a, p.plain, func(c *value, _ int) *value { return g.shlEach(c, [4]int64{0, 2, 0, 2}) })
		times(Ed, blend(negated(even, lane(rI, 1)), rM.both), w.each(Hh.both), p.plain,
			func(c *value, k int) *value { return g.addIn(even, c, c, rI.both(k)) })
		times(Kj, blend(rM.both, Ed.both), blend(Ed.both, rI.both), p.plain, func(c *value, _ int) *value {
			x := g.add(c, g.swap(c))
			return g.addIn(even, x, x, c)
		})
		a = w.each(lane(Ed, 0))
		times(EE, a, a, p.plain, plain)
		times(jz, blend(lane(Kj, 1), jz.both), blend(lane(rM, 1), EE.both), p.plain, plain)
		times(DE, blend(Kj.both, EE.both), w.each(func(k int) *value { return g.swap(Ed.both(k)) }), p.plain, plain)
		times(ew, blend(ew.both, lane(Kj, 0)), w.each(func(k int) *value {
			return g.addIn(odd, DE.one(1, k), jz.one(0, k), EE.both(k))
		}), p.plain, plain)
		times(bX, w.each(columns("(v x)", R11, -1, p.allFresh)), w.each(lane(jz, 1)), p.plain,
			func(c *value, k int) *value { return g.addIn(odd, c, c, DE.one(0, k)) })
		for x, want := range map[*couple]func(k int) ranges{ew: p.allFresh, jz: p.allFresh, bX: withX} {
			within(w.each(func(k int) *value { return &value{ranges: x.ranges(k)} }), want)
		}
		g.emit(w.body, &w.masks)
	})
	w.body.SUBQ(imm8(8), R11)
	w.body.SUBQ(imm8(8), R13)
	w.body.DECQ(R10)
	w.body.JNE(f.to("loop"))
	for i, from := range places {
		w.move(from, state+i)
	}
	f.MOVQ(RDI, R9)
	f.MOVQ(RCX, R10)
	f.LEAQ(at(-1, RSI).Idx(RCX, 8), R11)
	f.LEAQ(at(-1, RDX).Idx(RCX, 8), R13)
	w.masks.set(f)
	f.line("%s", strings.TrimSuffix(w.body.String(), "\n"))
	f.RET()
}
