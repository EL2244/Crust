package main

import (
	"fmt"
	"slices"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// double and steps make four products a round, one in each lane (chapter 10). Vector v of a loop
// is the elements d[4v] to d[4v + 3].
type loopWriter struct {
	*ifmaField
	g      *graph
	masks  maskSet
	stored map[int]func(k int) ranges
}

func (p *ifmaField) newLoop(masks ...int) *loopWriter {
	w := &loopWriter{p, newGraph(), slices.Concat(p.masks, masks), map[int]func(int) ranges{}}
	w.masks.set()
	return w
}

func (w *loopWriter) address(v, lane, k int) Mem { return plane(RDI, k).Offset(8 * (4*v + lane)) }

// vector is limb k of a vector, and one that of one of its lanes, in all lanes.
func (w *loopWriter) vector(v, k int) *value {
	return w.g.load(w.address(v, 0, k), fmt.Sprint(v, k), w.stored[v](k))
}
func (w *loopWriter) one(v, lane, k int) *value {
	return w.g.spread(w.address(v, lane, k), fmt.Sprint(v, k), w.stored[v](k)[lane])
}

func (w *loopWriter) store(v int, e element) {
	for _, k := range w.order {
		w.g.store(e[k], w.address(v, 0, k), fmt.Sprint(v, k))
	}
	w.stored[v] = func(k int) ranges { return e[k].ranges }
}

// times ends the code so far by a call of the product.
func (w *loopWriter) times(a, b element, o offsets) element {
	c := w.call(w.g, w.masks, a, b, o)
	w.g.note("sums of products, carries, stores")
	return c
}

// twiceOffsets keep the differences of double from being negative, so that they need no bias. state has the ranges of
// (s, eta, t, H) in the loop, and enter brings fresh elements there.
type twiceOffsets struct {
	first, second offsets
	state         func(k int) ranges
	enter         func(g *graph, x element) element
}

// double is frame.double: w = H − s, e = w − t, (ee, G, u, tt) = (e, e, w, t)·(e, s, w, t), F = G − u,
// and (s, eta, t, H) = (G, F, F, F)·(ee, eta, F, tt).
func (p *ifmaField) double() {
	const first, state = 0, 1
	const s, t, H = 0, 2, 3
	const G, u = 1, 2
	multiplies("double" + p.name)
	Comment("A lane holds one product of a round. d[0] to d[3] keep (ee, G, u, tt), and d[4] to d[7] the state (s, eta, t, H).")
	w := p.newLoop(lane0|lane1|lane2, lane0|lane1, lane0|lane2|lane3, lane1|lane2|lane3, lane1, lane2)
	g := w.g
	w.stored[state] = p.allFresh
	g.note("The state is raised.")
	entered := p.twice.enter(g, w.each(func(k int) *value { return w.vector(state, k) }))
	within(entered, p.twice.state)
	w.store(state, entered)
	g.emit(w.masks)

	Label("turn")
	w.stored[state] = p.twice.state
	g.note("(e, e, w, t)·(e, s, w, t)")
	a := w.each(func(k int) *value {
		x := g.subIn(lane0|lane1|lane2, w.one(state, t, k), w.one(state, H, k), w.one(state, s, k))
		return g.subIn(lane0|lane1, x, x, w.one(state, t, k))
	})
	b := p.secondFactorIn(g, lane0|lane2|lane3, w.each(func(k int) *value { return w.one(state, s, k) }), a)
	c := p.carry(g, w.times(a, b, p.twice.first), p.twice.first)
	w.store(first, c)
	g.note("(G, F, F, F)·(ee, eta, F, tt)")

	a = w.each(func(k int) *value {
		return g.subIn(lane1|lane2|lane3, w.one(first, G, k), w.one(first, G, k), w.one(first, u, k))
	})
	b = p.secondFactorIn(g, lane2, w.each(func(k int) *value { return g.blend(lane1, c[k], w.vector(state, k)) }), a)
	c = p.carry(g, w.times(a, b, p.twice.second), p.twice.second)
	within(c, p.twice.state)
	w.store(state, c)
	g.emit(w.masks)
	DECQ(RCX)
	JNE(LabelRef("turn"))
	p.leaveProducts()
}

// steps is frame.steps in five rounds, for the column (x, n), where m is the n of the column before and v the x of the
// next. Against frame.join: n = y, N = Y, r = its m, K = 2k, M = 2Y, I = 4h² and D = K·d. planes.join has w and b.
// With h = b − X and H = b + 2X:
//
//	(n, h, −m)·(e, h, e)            N = w − m·e, r = n·e − N, I = 4h², M = 2N
//	(r, I, M)·(r, H, h)             E = r² − I·H, d = M·h
//	(E, E, d)·(r, E, I)             K = 2r·E + d·I, j = r·E + d·I
//	(K, EE, j, z)·(d, E, M, EE)     D, EEE, jM, z
//	(e, x, K, v)·(EEE, z, jM + EE, z)  e, X = x·z + D, w, b
//
// Round i leaves what stands on its right in vector i, by lanes (r, I, M), (E, –, d), (K, EE, j), (D, EEE, jM, z) and
// (e, X, w, b). Sums of products are made before the carry where there is one. The last lane of the first three rounds
// is not used.
func (p *ifmaField) steps() {
	const rIM, Ed, KEEj, Dz, state = 0, 1, 2, 3, 4
	const X, b = 1, 3
	xs, ns := RSI, RDX
	multiplies("steps" + p.name)
	pointAt(xs, "a")
	pointAt(ns, "b")
	Comment("SI and DX walk down the columns (x, n). A lane holds one product of a round. From d on, four elements each keep",
		"(r, I, M), (E, d in lane 2), (K, EE, j), (D, EEE, jM, z) and the state (e, X, w, b). _asm/loops.go has the rounds.")
	LEAQ(index(xs, RCX).Offset(-8), xs)
	LEAQ(index(ns, RCX).Offset(-8), ns)
	w := p.newLoop(lane0, lane1, lane2, lane3, lane0|lane2)

	Label("turn")
	g := w.g
	states := func(k int) ranges {
		r := p.allFresh(k)
		for l := range r {
			r[l].hi += p.slack[l]
		}
		return r
	}
	w.stored[state], w.stored[Dz] = states, p.allFresh
	// The columns are read sixteen bytes at a time, since the address steps (secrets.go).
	columns := func(base Register, at, k int, s span) *value {
		return g.pair(plane(base, k).Offset(8*at), same(s.lo, s.hi))
	}
	round := func(i int, a, b element, sums func(c *value, k int) *value) element {
		c := w.times(a, p.secondFactor(g, b), p.step[i])
		return p.carry(g, w.each(func(k int) *value { return sums(c[k], k) }), p.step[i])
	}

	g.note("(n, h, -m)·(e, h, e)")
	ehe := w.each(func(k int) *value {
		x := g.pick(w.vector(state, k), [4]int64{0, b, 0, 0})
		return g.subIn(lane1, x, x, w.vector(state, k))
	})
	forH := p.bias(func(k int) int64 { return -ehe[k].ranges[1].lo })
	forM := p.bias(func(k int) int64 { return p.loose(k).hi })
	c := round(0, w.each(func(k int) *value {
		bias := g.constant([4]int64{0, forH[k], forM[k], 0})
		x := g.subIn(lane2, columns(ns, 0, k, p.loose(k)), bias, columns(ns, 1, k, p.loose(k)))
		return g.addIn(lane1, x, ehe[k], bias)
	}), ehe, func(c *value, k int) *value {
		c = g.addIn(lane2, c, c, w.vector(state, k))
		c = g.subIn(lane0, c, c, g.pick(c, [4]int64{2, 2, 2, 2}))
		return g.shlEach(c, [4]int64{0, 2, 1, 0})
	})
	w.store(rIM, c)
	g.note("(r, I, M)·(r, H, h)")

	last := c
	c = round(1, last, w.each(func(k int) *value {
		x := g.subIn(lane2, last[k], w.one(state, b, k), w.one(state, X, k))
		x = g.addIn(lane1, x, w.one(state, b, k), w.one(state, X, k))
		return g.addIn(lane1, x, x, w.one(state, X, k))
	}), func(c *value, _ int) *value { return g.subIn(lane0, c, c, g.pick(c, [4]int64{1, 1, 1, 1})) })
	w.store(Ed, c)
	g.note("(E, E, d)·(r, E, I)")

	last = c
	c = round(2, w.each(func(k int) *value { return g.pick(last[k], [4]int64{0, 0, 2, 2}) }),
		w.each(func(k int) *value { return g.gather(last[k], w.vector(rIM, k), [4]int64{4, 0, 5, 0}) }),
		func(c *value, _ int) *value {
			x := g.addIn(lane0|lane2, c, c, g.pick(c, [4]int64{2, 1, 0, 3}))
			return g.addIn(lane0, x, x, c)
		})
	w.store(KEEj, c)
	g.note("(K, EE, j, z)·(d, E, M, EE)")

	last = c
	c = round(3, w.each(func(k int) *value { return g.blend(lane3, last[k], w.vector(Dz, k)) }),
		w.each(func(k int) *value {
			return g.blend(lane2, g.gather(last[k], w.vector(Ed, k), [4]int64{6, 4, 1, 1}), w.vector(rIM, k))
		}), func(c *value, _ int) *value { return c })
	within(c, p.allFresh)
	w.store(Dz, c)
	g.note("(e, x, K, v)·(EEE, z, jM + EE, z)")

	last = c
	c = round(4, w.each(func(k int) *value {
		x := g.gather(columns(xs, -1, k, p.fresh(k)), w.vector(state, k), [4]int64{4, 1, 0, 0})
		return g.blend(lane2, x, w.one(KEEj, 0, k))
	}), w.each(func(k int) *value {
		x := g.pick(last[k], [4]int64{1, 3, 2, 3})
		return g.addIn(lane2, x, x, w.one(KEEj, 1, k))
	}), func(c *value, k int) *value { return g.addIn(lane1, c, c, w.one(Dz, 0, k)) })
	within(c, states)
	w.store(state, c)
	g.emit(w.masks)
	SUBQ(U8(8), xs)
	SUBQ(U8(8), ns)
	DECQ(RCX)
	JNE(LabelRef("turn"))
	p.leaveProducts()
}
