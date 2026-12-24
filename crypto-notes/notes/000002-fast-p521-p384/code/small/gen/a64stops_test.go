package main

import (
	"slices"
	"strings"
	"testing"
)

// Lines on P-384 that the writers would put down wrongly. a, b and c are tight, l is loose, w wide and h has H added.
func TestLines384Stop(t *testing.T) {
	write := func(text string) {
		m := &lines384{home: map[string]site{}}
		for i, name := range strings.Fields("a b c l h H r w") {
			m.home[name] = site{"x0", 48 * i}
		}
		m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd, m.frame.out = 0, 96, 16, 2048, 96
		m.write(&file{print: printA64, names: map[string]string{"mem": "x28"}}, text, map[string]class{"l": loose, "w": wide, "h": withH}, 0, 28)
	}
	write("r = a*b + w + 2*c - a + l; r = a*a + 2*b; r = half(a); r = unh(h); x, y = a*b - 2*H, b*a - 2*H")
	for text, why := range map[string]string{
		"r = f(a)":                              "no such call",
		"x := a + b":                            "nothing waits",
		"x ~ a*b":                               "products are reduced",
		"r = a*(b*c + a)":                       "not an element",
		"r = a*b + z":                           "no value",
		"x, y = a*b, b*a; u, v = x*a, b*a":      "are no pair",
		"r = a*z":                               "no value",
		"x := a*b; r = x + a; r = x + b":        "was not kept",
		"r = a*b + f(a)":                        "a call stands alone",
		"r = half(l)":                           "does not take",
		"r = unh(a)":                            "does not take",
		"r = a*b + 2*a*a":                       "a multiple of a square",
		"r = a*b - a*a":                         "a multiple of a square",
		"r = a*a + 2*l":                         "twice a loose element",
		"r = a*b - a*c":                         "a multiple of a product",
		"x := a*b + c":                          "not a wide value",
		"x := l*l + l*a":                        "not a wide value",
		"x := -a*b":                             "not a wide value",
		"r = a*b - w":                           "a multiple of a wide value",
		"r = a*b + 2*(2*c)":                     "a multiple of an element",
		"r = a*b + a + b + c + l":               "a sum is too large",
		"r = 2*l*a + w + w + w + w + w + w + w": "a sum is too large",
		"x, y = a*b + c, b*a":                   "the lanes differ",
		"x, y = a*b + c, b*a - c":               "the lanes differ",
		"x, y = a*b + c, b*a + a*c":             "the lanes differ",
		"x, y = a*b - H, b*a - H":               "H comes twice",
		"x, y = a*b - 2*H, b*a - 2*c":           "H comes twice",
		"x, y = (2*a + b)*b, (2*b + a)*a":       "a sum begins with an element",
		"x, y = 2*a*b, 2*b*a":                   "a multiple of a product",
		"x, y = a*b, -b*a":                      "a multiple of a product",
		"x, y = w*a, w*b":                       "a wide value",
	} {
		refuses(t, why, func() { write(text) })
	}
	refuses(t, "no room for words", func() {
		combStep384(&file{print: printA64, names: map[string]string{"mem": "x28", "row": "x1"}}, "", strings.Repeat("a, b = W*xU, W*xV; W = a*b; ", 5)+"W = W*W", "")
	})
	refuses(t, "not stored in words", func() { new(lines384).settled(new(element384)) })
	refuses(t, "among the names of the frame", func() { calls384(&file{print: printA64}, 1, "scale", walk{tableAt384 - 96, 0}, walk{tableAt384, 0}) })
}

// Values beyond what an instruction, a place or a list holds.
func TestRangesA64Stop(t *testing.T) {
	const outside = "is not within"
	lanes, words := new(plan).sides()
	in := func(e extent) *planned { return &planned{extent: e, by: new(instr)} }
	many := func(n int, e extent) (x []*planned) {
		for range n {
			x = append(x, in(e))
		}
		return x
	}
	but := func(x []*planned, i int, e extent) []*planned { x[i] = in(e); return x }
	of := func(x []*planned) factor { return func(i int) *planned { return x[i] } }
	least, limb := between(-1<<63, 0), between(0, 1<<48-1)
	h := func() *hybrid { return newHybrid(&[][2]uint64{}) }
	five := func(h *hybrid, e extent) *fiveVectors {
		x := &fiveVectors{r: [9]extent(slices.Repeat([]extent{e}, 9))}
		for n := range x.v {
			x.v[n] = h.lent(n)
		}
		return x
	}
	carry := func(e extent) func() { return func() { h := h(); x := five(h, unsigned(64)); x.r[0] = e; h.carry(x) } }
	term := func(signed bool, x, y, sum extent) func() {
		return func() { h().term(&wideSum{in(extent{}), in(extent{}), sum}, signed, in(x), in(y)) }
	}
	top := func(k int) twoSums { // a column whose high part is full
		c := lanes.term(twoSums{}, lanes.raise(in(between(0, 1)), k), in(between(0, 1)))
		c.high.extent = between(0, 1<<63-1)
		return c
	}
	carry(unsigned(64))()
	term(false, unsigned(64), unsigned(64), unsigned(64))()
	lanes.wordsOf(many(8, limb))
	for name, wrong := range map[string]func(){
		"neg in lanes": func() { lanes.neg(in(least)) },
		"neg":          func() { words.neg(in(least)) },
		"factor":       func() { words.term(twoSums{}, words.raise(in(between(0, 1)), 3), in(least)) },
		"high part": func() {
			words.term(twoSums{}, raised{limb: in(between(0, 1<<40)), up: in(extent{}), scale: 3}, in(between(0, 1<<40)))
		},
		"saturates":        func() { lanes.term(top(3), lanes.raise(in(between(0, 1)), 3), in(between(0, 1))) },
		"piece":            func() { lanes.four(pipeVector, between(0, 1<<31), "") },
		"upper piece":      func() { lanes.pieces(of(but(many(8, limb), 7, between(0, 1<<55)))) },
		"piece in words":   func() { x := of(but(many(8, between(0, 1)), 0, between(0, 1<<54))); words.pieces384(x, x, true) },
		"lowest limb":      func() { lanes.wordsOf(but(many(8, limb), 0, between(-1, 0))) },
		"top limb":         func() { lanes.wordsOf(but(many(8, limb), 7, between(0, 1<<49))) },
		"sum of products":  func() { words.more(in(between(0, 1<<63-1)), in(between(0, 1)), in(between(0, 1))) },
		"negative limb":    carry(between(-1, 0)),
		"wide limb":        carry(unsigned(65)),
		"left word":        term(false, between(-1, 0), unsigned(1), unsigned(1)),
		"right word":       term(true, unsigned(1), unsigned(64), unsigned(1)),
		"factor in memory": func() { laidOut(0, "r", 0, five(h(), unsigned(61)).r) },
		"two words":        term(false, unsigned(1), unsigned(1), unsigned(128)),
		"term of a leaf": func() {
			g := new(listing)
			g.product(entrant{c: g.given("{d}", 0, leafC).by(2)}, g.number(1), g.number(1))
		},
	} {
		t.Run(name, func(t *testing.T) { refuses(t, outside, wrong) })
	}

	narrowed := func(r *extent, write func()) func() {
		return func() {
			defer func(was extent) { *r = was }(*r)
			*r = between(0, 1)
			write()
		}
	}
	text := func() *file {
		return &file{print: printA64, names: map[string]string{"mem": "x28", "d": "x0", "a": "x1", "n": "x3"}}
	}
	refuses(t, outside, narrowed(&tightLimbs[3], carry(unsigned(64))))
	refuses(t, outside, narrowed(&entryRange, func() { lookUpSVE(text()) }))
	refuses(t, outside, func() { words.subUp(in(least), in(between(0, 1)), 1) })
	for _, r := range [][2]extent{{between(0, 1<<56), between(-1<<60, 1<<60)}, {pairs384.fresh, between(-1<<48, 1<<48)}} {
		field := pairs384
		field.fresh, field.loose = r[0], r[1]
		refuses(t, outside, func() { field.stepPairs(text()) })
	}

	list := func(from int, product func(g *listing, x blend)) func() {
		return func() {
			defer func(lists, given int) { sveLists, sveGiven = sveLists[:lists], sveGiven[:given] }(len(sveLists), len(sveGiven))
			g := &listing{bases: map[string]int{"{d}": 0, "far": 1 << 15, "farther": 1 << 16}}
			product(g, g.given("{d}", 0, between(0, 1)))
			g.write(&file{print: printA64}, "{d}", from)
		}
	}
	list(64, func(g *listing, x blend) { g.mul(x, x.by(2047)) })()
	refuses(t, "the room is taken", list(64, func(g *listing, x blend) { g.given("{d}", 64, leafA) }))
	refuses(t, "the room is taken", list(64, func(g *listing, x blend) { g.given("far", 0, leafA); g.given("far", 56, leafA) }))
	refuses(t, "no room", list(4096, func(g *listing, x blend) { g.mul(x, x) }))
	refuses(t, "cannot hold", list(64, func(g *listing, x blend) { g.mul(x, x.by(2048)) }))
	refuses(t, "cannot hold", list(64, func(g *listing, x blend) { g.mul(x, g.given("far", 0, between(0, 1)).by(2)) }))
	refuses(t, "cannot hold", list(64, func(g *listing, x blend) { g.product(entrant{base: "farther"}, x, x) }))
	refuses(t, "left over", list(64, func(g *listing, x blend) { g.into("y", "{d}", 0) }))
	for text, why := range map[string]string{"y = x*z": "no value", "y = x*x + x*x": "a product too many", "y = x + x": "cannot write", "y, z = x*x, x*x": "cannot write"} {
		refuses(t, why, list(64, func(g *listing, x blend) { g.let("x", x); g.run(text) }))
	}
	for text, why := range map[string]string{"y = x*z": "no value", "y = x*half(x)": "not a name", "y = (x + x)*x": "a left factor is a name",
		"y := x + x": "not a product", "y := 2*x*x": "not a product", "between: y ~ x": "cannot write", "y, z = x, x": "cannot write",
		"y ~ x + x; z := y*x": "is not carried"} {
		refuses(t, why, func() { (&sheet{named: map[string]*entry{"x": {carried: true}}}).read(text) })
	}
	refuses(t, "parked for too long", func() {
		ring := newChain("", pace{}).words.ring
		first := ring(many(8, limb))
		ring(many(64, limb))
		first(0)
	})
	refuses(t, "begins with a sum", func() { lanes.mla(nil, true, 0, nil, nil) })
	refuses(t, "begins with a minus", func() { h := h(); h.sum([]int{-1}, []*fiveVectors{five(h, between(0, 0))}, nothingLater) })
	refuses(t, "too large", func() { h := h(); h.sum([]int{32}, []*fiveVectors{five(h, between(0, 0))}, nothingLater) })
	refuses(t, "no word", func() { h().read(new(inMemory), "a0") })
	refuses(t, "overlap", func() { disjoint([2]int{timesK - 8, 16}) })
	refuses(t, "overlap", func() { disjoint([2]int{timesBelow + timesFrame - 8, 16}) })
	refuses(t, "the frame is full", func() { (&sheet{places: []int{0}, until: []int{1, 1}}).place(&entry{at: never}, 1, nil) })
}

// Orders and instructions that the schedulers cannot take.
func TestOrdersA64Stop(t *testing.T) {
	refuses(t, "for another plan", func() { (&plan{order: "twice384", list: make([]*instr, 1<<14)}).ordered(nil) })
	refuses(t, "names no instruction", func() { (&plan{order: "twice384", list: make([]*instr, 1)}).ordered(nil) })
	refuses(t, "for another formula", func() { (&sheet{name: "column521"}).order() })
	refuses(t, "no order for", func() { findTurns(&sheet{name: "lost"}, nil) })
	refuses(t, "weave does not know", func() { effects("umulh x1, x2, x3") })
	refuses(t, "stuck", func() {
		x := &entry{beside: true}
		x.terms, x.times = []*entry{x}, []int{1}
		(&sheet{nodes: []*entry{x}}).fill([]*entry{x})
	})
	refuses(t, "no register to spill", func() {
		_, s := new(plan).sides()
		s.busy = steps(0, 1, 30)
		s.put(s.add(s.power(3), s.power(4)), scratchAt)
		s.write(&file{print: printA64, names: map[string]string{"mem": "x28"}})
	})
	timed := func(name string, ops ...string) func() {
		return func() { timedA64(&file{print: printA64}, name, func(f *file) { f.ops(ops...) }) }
	}
	refuses(t, "does not know", timed("lost", "adcs x1, x2, x3"))
	refuses(t, "missing or for other code", timed("lost", "add x1, x2, x3"))
	refuses(t, "an index is a byte", func() { (&a64Comb{sets: [4]combSet{{10, 16, 0}}}).digits() })
	refuses(t, "an index is a byte", func() { (&a64Comb{sets: [4]combSet{{8, 17, 0}}}).digits() })
	refuses(t, "for another comb", func() {
		c := comb521()
		c.sets[0], c.sets[3] = combSet{9, 16, 0}, combSet{9, 16, 384}
		c.argued521()
	})
}

func TestFormulasStop(t *testing.T) {
	for text, why := range map[string]string{"x": "no formula", "x = f()": "one name", "x = f(a + b)": "one name", "x = a&b": "not a sum",
		"x = (a*b)*c": "three factors", "x = 1e3*a": "whole number"} {
		refuses(t, why, func() { formulas(text)[0].reads() })
	}
	refuses(t, "no value", func() { workOut(formulas("x = a"), nil, nil, nil) })
	refuses(t, "cannot write", func() { inCalls("x = f(a)", nil, nil) })
}

func TestFramesStop(t *testing.T) {
	text := written()
	refuses(t, "lies elsewhere", func() { framesTold(replaced(text, "Lfastp384_core_mul_a64_v2", "offset 72,", "offset 73,")) })
	refuses(t, "not told", func() { framesTold(replaced(text, "Lfastp384_core_mul_a64_v2", "offset 79", "same_value 79")) })
	odd := strings.NewReplacer("sp, #1008\n", "sp, #1000\n", "31, 17552\n", "31, 17544\n", "31, 1168\n", "31, 1160\n")
	refuses(t, "another frame", func() { framesTold(odd.Replace(text)) })
}
