package main

import (
	"fmt"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// TWICE and STEP make four products a round, one in each lane (chapter 10). Vector v of a loop
// is the elements d[4v] to d[4v + 3]. Many lanes move by a store and a broadcast load, which take no vector port
// (chapter 11). tests/formula_test.c compares both units with c/formulas.c.
type loopWriter struct {
	*ifmaField
	g      *graph
	body   *file
	masks  maskSet
	base   Register
	room   int // elements behind base
	stored map[int]func(k int) ranges
	names  []string // of the lanes of each vector, for remarks
}

func (p *ifmaField) newLoop(f *file, base Register, room int, names ...string) *loopWriter {
	body := x86File()
	body.unit, body.forIFMA = f.unit, f.forIFMA
	return &loopWriter{p, newGraph(), body, slices.Clone(p.masks), base, room, map[int]func(int) ranges{}, names}
}

func (w *loopWriter) address(v, lane, k int) Mem {
	require(4*v+4 <= w.room, "elements behind d")
	return at(stride*k+4*v+lane, w.base)
}

// vector is limb k of a vector, and one that of one of its lanes, in all lanes.
func (w *loopWriter) vector(v, k int) *value {
	return w.g.load(w.address(v, 0, k), w.stored[v](k)).as("(%s)[%d]", w.names[v], k)
}
func (w *loopWriter) one(v, lane, k int) *value {
	return w.g.spread(w.address(v, lane, k), w.stored[v](k)[lane]).as("%s[%d]", strings.Fields(w.names[v])[lane], k)
}

func (w *loopWriter) store(v int, e element) {
	for _, k := range w.order {
		w.g.store(e[k], w.address(v, 0, k)).as("(%s)[%d]", w.names[v], k)
	}
	w.stored[v] = func(k int) ranges { return e[k].ranges }
}

// times ends the code so far by a call of the product.
func (w *loopWriter) times(a, b element, o offsets) element {
	return w.call(w.g, w.body, &w.masks, a, b, o)
}

// twiceOffsets keep the differences of TWICE from being negative, so that they need no multiple of p. state has the
// ranges of (s, eta, t, H) in the loop, and enter brings fresh elements there.
type twiceOffsets struct {
	first, second offsets
	state         func(k int) ranges
	enter         func(g *graph, x element, lanes [4]int) element // which have these of (s, eta, t, H)
}

// twiceUnit is fastp_plane_double of c/formulas.c, in the rounds of twiceLines: w = H − s, e = w − t,
// (ee, G, u, tt) = (e, e, w, t)·(e, s, w, t), F = G − u, and (s, eta, t, H) = (G, F, F, F)·(ee, eta, F, tt).
func (p *ifmaField) twiceUnit(f *file) {
	const first, state, zeros = 0, 1, 2
	const s, t, H = 0, 2, 3
	const G, u = 1, 2
	w := p.newLoop(f, RDI, twiceRoom, "ee G u tt", "s eta t H")
	g := w.g
	w.stored[state] = p.allFresh
	g.note = "the state, into the ranges of the loop"
	entered := p.twice.enter(g, w.each(func(k int) *value { return w.vector(state, k) }), [4]int{0, 1, 2, 3})
	within(entered, p.twice.state)
	w.store(state, entered)
	g.emit(w.body, &w.masks)

	w.body.onLine("loop")
	w.body.note(pacing, "SPACED")
	w.body.TESTL(EBX, ECX)
	w.body.JNE(f.to("free"))
	w.body.LFENCE()
	w.body.label("free")
	w.stored[state] = p.twice.state
	w.body.timed(w.body.unit, nil, func() {
		g.note = "(e, e, w, t)·(e, s, w, t), for w = H − s and e = w − t"
		a := w.each(func(k int) *value {
			x := g.subIn(lane0|lane1|lane2, w.one(state, t, k), w.one(state, H, k), w.one(state, s, k))
			return g.subIn(lane0|lane1, x, x, w.one(state, t, k))
		})
		b := p.raisedIn(g, lane0|lane2|lane3, w.each(func(k int) *value { return w.one(state, s, k) }), a)
		c := p.carry(g, w.times(a, b, p.twice.first), p.twice.first)
		w.store(first, c)

		g.note = "(G, F, F, F)·(ee, eta, F, tt), for F = G − u"
		a = w.each(func(k int) *value {
			return g.subIn(lane1|lane2|lane3, w.one(first, G, k), w.one(first, G, k), w.one(first, u, k))
		})
		b = p.raisedIn(g, lane2, w.each(func(k int) *value { return g.blend(lane1, c[k], w.vector(state, k)) }), a)
		c = p.carry(g, w.times(a, b, p.twice.second), p.twice.second)
		within(c, p.twice.state)
		w.store(state, c)
		g.emit(w.body, &w.masks)
	})

	w.masks.set(f)
	f.note("BX = %d if SPACED, for turns with no such bit in CX; else all ones, for none, as CX is not 0", p.spaced-1)
	f.KMOVW(K0, EAX)
	f.MOVL(I32(-1), EBX)
	f.MOVL(imm32(p.spaced-1), EDX)
	f.TESTL(imm32(layout("SPACED")), EAX)
	f.CMOVQNE(RDX, RBX)
	f.line("%s", strings.TrimSuffix(w.body.String(), "\n"))
	f.DECQ(RCX)
	f.JNE(f.to("loop"))
	p.carryState(f, w.address(zeros, 0, 0))
}

// carryState ends TWICE.
func (p *ifmaField) carryState(f *file, zeros Mem) {
	f.note("a sum with zero carries the state")
	f.VPXOR(X0, X0, X0)
	for k := range p.limbs() {
		for at := 0; at < 32; at += 8 * lanes {
			f.VMOVDQU(z(0), zeros.Offset(8*stride*k+at))
		}
	}
	f.ADDQ(imm8(32), RDI)
	f.MOVQ(RDI, RSI)
	f.LEAQ(byteAt(32, RDI), RDX)
	f.MOVL(I32(4), ECX)
	f.XORL(EBX, EBX)
	f.JMP(unitAt(p.name + "sum"))
}

// stepUnit is fastp_step of c/formulas.c, for the column (x, n), where m is the n of the column before and v the x of
// the next. It makes the products of stepLines in the same rounds, and adds them up at once: before the carry, where
// there is one. I is twice the I of fastp_step and stepLines, M = 2N, K is the last k of fastp_step, and jM the Nn of
// stepLines. Round i leaves vector i:
//
//	0  (n, h, −m)·(e, h, e)              N = w − m·e, (r, I, M) = (n·e − N, 4h², 2N)    h = b − X
//	1  (r, I, M)·(r, H, h)               (E, _, d) = (r² − I·H, _, M·h)                 H = b + 2X
//	2  (E, E, d)·(r, E, I)               (K, EE, j) = (2r·E + d·I, E², r·E + d·I)
//	3  (K, EE, j, z)·(d, E, M, EE)       (D, EEE, jM, z)
//	4  (e, x, K, v)·(EEE, z, jM + EE, z) (e, X, w, b), where X = x·z + D
//
// The last lane of the first three rounds is not used.
func (p *ifmaField) stepUnit(f *file) {
	const round0, round1, round2, round3, state = 0, 1, 2, 3, 4
	const r, I, M = 0, 1, 2 // the lanes of these vectors
	const E, d = 0, 2
	const K, EE = 0, 1
	const D, EEE, jM, z = 0, 1, 2, 3
	const e, X, b = 0, 1, 3
	const other = 4 // gather numbers the lanes of its second vector from here
	w := p.newLoop(f, R9, stepRoom, "r I M _", "E _ d _", "K EE j _", "D EEE jM z", "e X w b")
	g := w.g
	states := func(k int) ranges {
		s := p.allFresh(k)
		for l := range s {
			s[l].hi += p.slack[l]
		}
		return s
	}
	w.stored[state], w.stored[round3] = states, p.allFresh
	// The columns are read sixteen bytes at a time, since the address steps (x86.go, Granite Rapids).
	columns := func(name string, base Register, i, k int, s span) *value {
		return g.pair(at(stride*k+i, base), same(s.lo, s.hi)).as("%s[%d]", name, k)
	}
	round := func(i int, a, b element, sums func(c *value, k int) *value) element {
		c := w.times(a, p.raised(g, b), p.step[i])
		g.note = fmt.Sprintf("round %d: %s", i, []string{"N = w − m·e, (r, I, M) = (n·e − N, 4h², 2N)", "E = r² − I·H",
			"(K, j) = (2r·E + d·I, r·E + d·I)", "no sums", "X = x·z + D"}[i])
		return p.carry(g, w.each(func(k int) *value { return sums(c[k], k) }), p.step[i])
	}

	w.body.timed(w.body.unit, nil, func() {
		g.note = "round 0: (n, h, −m)·(e, h, e), for h = b − X"
		ehe := w.each(func(k int) *value {
			x := g.pick(w.vector(state, k), [4]int64{e, b, e, e})
			return g.subIn(lane1, x, x, w.vector(state, k))
		})
		forH := p.bias(func(k int) int64 { return -ehe[k].ranges[1].lo })
		forM := p.bias(func(k int) int64 { return p.loose(k).hi })
		c := round(0, w.each(func(k int) *value { // (n, h, −m): a pair of words puts n in lane 0
			bias := g.constant([4]int64{0, forH[k], forM[k], 0}).as("a bias for h and −m")
			x := g.subIn(lane2, columns("(n m)", R13, 0, k, p.loose(k)), bias, columns("(m _)", R13, 1, k, p.loose(k)))
			return g.addIn(lane1, x, ehe[k], bias)
		}), ehe, func(c *value, k int) *value {
			c = g.addIn(lane2, c, c, w.vector(state, k)) // N
			c = g.subIn(lane0, c, c, g.pick(c, all(2)))
			return g.shlEach(c, [4]int64{0, 2, 1, 0})
		})
		w.store(round0, c)

		g.note = "round 1: (r, I, M)·(r, H, h), for H = b + 2X"
		last := c
		c = round(1, last, w.each(func(k int) *value {
			x := g.subIn(lane2, last[k], w.one(state, b, k), w.one(state, X, k))
			x = g.addIn(lane1, x, w.one(state, b, k), w.one(state, X, k))
			return g.addIn(lane1, x, x, w.one(state, X, k))
		}), func(c *value, _ int) *value { return g.subIn(lane0, c, c, g.pick(c, all(1))) })
		w.store(round1, c)

		g.note = "round 2: (E, E, d)·(r, E, I)"
		last = c
		c = round(2, w.each(func(k int) *value { return g.pick(last[k], [4]int64{E, E, d, d}) }),
			w.each(func(k int) *value {
				return g.gather(last[k], w.vector(round0, k), [4]int64{other + r, E, other + I, E})
			}),
			func(c *value, _ int) *value {
				x := g.addIn(lane0|lane2, c, c, g.pick(c, [4]int64{2, 1, 0, 3})) // j in both
				return g.addIn(lane0, x, x, c)
			})
		w.store(round2, c)

		g.note = "round 3: (K, EE, j, z)·(d, E, M, EE)"
		last = c
		c = round(3, w.each(func(k int) *value { return g.blend(lane3, last[k], w.vector(round3, k)) }),
			w.each(func(k int) *value {
				x := g.gather(last[k], w.vector(round1, k), [4]int64{other + d, other + E, EE, EE})
				return g.blend(1<<M, x, w.vector(round0, k))
			}), func(c *value, _ int) *value { return c })
		within(c, p.allFresh)
		w.store(round3, c)

		g.note = "round 4: (e, x, K, v)·(EEE, z, jM + EE, z)"
		last = c
		c = round(4, w.each(func(k int) *value {
			x := g.gather(columns("(v x)", R11, -1, k, p.fresh(k)), w.vector(state, k), [4]int64{other + e, 1, 0, 0})
			return g.blend(lane2, x, w.one(round2, K, k))
		}), w.each(func(k int) *value {
			x := g.pick(last[k], [4]int64{EEE, z, jM, z})
			return g.addIn(lane2, x, x, w.one(round2, EE, k))
		}), func(c *value, k int) *value { return g.addIn(lane1, c, c, w.one(round3, D, k)) })
		within(c, states)
		w.store(state, c)
		g.emit(w.body, &w.masks)
	})

	f.MOVQ(RDI, R9)
	f.MOVQ(RCX, R10)
	f.LEAQ(at(-1, RSI).Idx(RCX, 8), R11)
	f.LEAQ(at(-1, RDX).Idx(RCX, 8), R13)
	w.masks.set(f)
	f.onLine("loop")
	f.line("%s", strings.TrimSuffix(w.body.String(), "\n"))
	f.SUBQ(imm8(8), R11)
	f.SUBQ(imm8(8), R13)
	f.DECQ(R10)
	f.JNE(f.to("loop"))
	f.RET()
}
