package main

import (
	"math"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// The checks of a graph stop the generator, and let the last value in range pass.
func TestGraphRefuses(t *testing.T) {
	defer func(n int) { spills = n }(spills)
	g := newGraph()
	in := func(lo, hi int64) *value { return g.arrives(0, same(lo, hi)) }
	inside := func(int) ranges { return same(1, 2) }
	emit := func(write func(g *graph, x *value)) func() {
		return func() { g := newGraph(); write(g, g.load(word(RSI, 0), "x", same(0, 1))); g.emit(maskSet{lane1}) }
	}
	wide := func(f func()) func() { return func() { width = 8; defer func() { width = 4 }(); f() } }
	const none = "<nil>"
	for i, c := range []struct {
		why   string
		wrong func()
	}{
		{"leaves 64 bits", func() { g.add(in(0, math.MaxInt64), in(0, 1)) }},
		{"leaves 64 bits", func() { g.add(in(1, 1), in(0, math.MaxInt64)) }},
		{"leaves 64 bits", func() { g.sub(in(math.MinInt64, 0), in(0, 1)) }},
		{none, func() { g.add(in(math.MinInt64, math.MaxInt64), in(0, 0)) }},
		{"leaves 64 bits", func() { g.shl(in(0, 1<<61), 2) }},
		{"leaves 64 bits", func() { g.shl(in(-1<<61-1, 0), 2) }},
		{none, func() { g.shl(in(1-1<<61, 1<<61-1), 2) }},
		{"may be negative", func() { g.shr(in(-1, 0), 1) }},
		{"leaves 52 bits", func() { g.mulLow(in(0, 0), in(0, 1<<52), in(0, 1)) }},
		{"leaves 52 bits", func() { g.mulLow(in(0, 0), in(0, 1), in(0, 1<<52)) }},
		{"may be negative", func() { g.mulHigh(in(0, 0), in(-1, 1), in(0, 1)) }},
		{"may be negative", func() { g.mulHigh(in(0, 0), in(0, 1), in(-1, 1)) }},
		{"no multiple", func() { g.lowUnder(in(0, 1), 8, in(128, 128)) }},
		{"no multiple", func() { g.lowUnder(in(0, 1), 8, in(256, 512)) }},
		{"not within", func() { within(element{in(1, 2), in(0, 2)}, inside) }},
		{"not within", func() { within(element{in(1, 2), in(1, 3)}, inside) }},
		{none, func() { within(element{in(1, 2)}, inside) }},
		{"lanes differ", wide(func() { g.seed([4]int64{1, 1, 1, 2}) })},
		{"in some lanes", func() { g.addIn(lane0, in(0, 0), in(0, 0), in(0, 0)).products() }},
		{"not a sum of products", func() { g.add(g.zero(), g.shl(in(0, 0), 1)).products() }},
		{"no mask", func() { maskSet{lane0}.register(lane1) }},
		{"overwritten", emit(func(g *graph, x *value) { g.store(g.zero(), word(RSI, 0), "x"); g.store(x, word(RDI, 0), "y") })},
		{none, emit(func(g *graph, x *value) { g.store(g.zero(), word(RDI, 0), "y"); g.store(x, word(RDI, 4), "y") })},
		{"never used", emit(func(g *graph, x *value) { g.add(x, x) })},
		{"lanes in 512 bits", wide(emit(func(g *graph, x *value) { g.leave(g.blend(lane1, x, x), 0) }))},
		{"too small", func() { spills = 7; a := new(allocator); a.slot(); a.slot() }},
		{none, func() { spills = 8; a := new(allocator); a.slot(); a.slot() }},
	} {
		if got := stops(c.wrong); !strings.Contains(got, c.why) {
			t.Errorf("%d: want %q, have %s", i, c.why, got)
		}
	}
}

// Each instruction gives the range that its operands allow.
func TestGraphRanges(t *testing.T) {
	g := newGraph()
	a := g.arrives(0, ranges{{-16, 32}, {1, 2}, {3, 4}, {5, 6}})
	b := g.arrives(1, ranges{{16, 64}, {7, 8}, {9, 10}, {11, 12}})
	most := g.arrives(2, same(1, 1<<52-1))
	both := func(a, b span) span { return span{a.lo, b.hi} }
	for name, c := range map[string]struct {
		*value
		want ranges
	}{
		"add":      {g.add(a, b), ranges{{0, 96}, {8, 10}, {12, 14}, {16, 18}}},
		"sub":      {g.sub(a, b), ranges{{-80, 16}, {-7, -5}, {-7, -5}, {-7, -5}}},
		"subIn":    {g.subIn(lane1, b, a, b), ranges{{16, 64}, {-7, -5}, {9, 10}, {11, 12}}},
		"blend":    {g.blend(lane0|lane3, a, b), ranges{{16, 64}, {1, 2}, {3, 4}, {11, 12}}},
		"ifSub":    {g.op(vpsubq, nothing, ifSub, b, a, b, both), ranges{{-16, 64}, {1, 8}, {3, 10}, {5, 12}}},
		"ifAdd":    {g.op(vpaddq, nothing, ifAdd, b, a, b, both), ranges{{-16, 64}, {1, 8}, {3, 10}, {5, 12}}},
		"shl":      {g.shl(a, 2), ranges{{-64, 128}, {4, 8}, {12, 16}, {20, 24}}},
		"shlEach":  {g.shlEach(a, [4]int64{1, 0, 2, 3}), ranges{{-32, 64}, {1, 2}, {12, 16}, {40, 48}}},
		"shr":      {g.shr(b, 2), ranges{{4, 16}, {1, 2}, {2, 2}, {2, 3}}},
		"sar":      {g.sar(a, 1), ranges{{-8, 16}, {0, 1}, {1, 2}, {2, 3}}},
		"low":      {g.low(a, 3), same(0, 7)},
		"lowUnder": {g.lowUnder(a, 3, g.constant(all(16))), same(16, 23)},
		"mulLow":   {g.mulLow(a, b, b), ranges{{-16, 1<<52 + 31}, {1, 1<<52 + 1}, {3, 1<<52 + 3}, {5, 1<<52 + 5}}},
		"mulHigh":  {g.mulHigh(a, most, most), ranges{{-16, 1<<52 + 30}, {1, 1 << 52}, {3, 1<<52 + 2}, {5, 1<<52 + 4}}},
		"mulHigh2": {g.mulHigh(a, most, b), ranges{{-16, 95}, {1, 9}, {3, 13}, {5, 17}}},
		"pick":     {g.pick(a, [4]int64{3, 0, 0, 2}), ranges{{5, 6}, {-16, 32}, {-16, 32}, {3, 4}}},
		"gather":   {g.gather(a, b, [4]int64{7, 4, 3, 1}), ranges{{11, 12}, {16, 64}, {5, 6}, {1, 2}}},
	} {
		if c.ranges != c.want {
			t.Errorf("%s: %d", name, c.ranges)
		}
	}
}

// Halves of products cancel in a difference, and count with their multiplicity.
func TestProducts(t *testing.T) {
	g := newGraph()
	x := g.load(word(RSI, 0), "", same(0, 1))
	one := g.mulLow(g.zero(), x, x)
	two := g.mulHigh(one, x, x)
	for want, v := range []*value{g.sub(two, two), g.sub(one, two), g.sub(x, two), g.add(one, two), g.add(two, two)} {
		if got := v.products(); got != want {
			t.Error(want, ": ", got)
		}
	}
}

// Graphs with other instructions, operands or places have other shapes.
func TestShape(t *testing.T) {
	seen := map[string]bool{}
	for _, c := range [][5]int{{0, 1, 0, 1, 1}, {0, 1, 1, 0, 1}, {0, 1, 1, 1, 1}, {4, 1, 1, 1, 1}, {0, 2, 1, 1, 1}, {0, 1, 1, 1, 2}} {
		g := newGraph()
		x := []*value{g.shl(g.load(word(RSI, c[0]), "", same(0, 1)), c[1]), g.shl(g.arrives(0, same(0, 1)), 1)}
		g.blend(c[4], x[c[2]], x[c[3]])
		if seen[g.shape()] {
			t.Error(c)
		}
		seen[g.shape()] = true
	}
}
