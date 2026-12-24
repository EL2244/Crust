package main

import (
	"fmt"
	"math"
	"os"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// refuses fails unless wrong stops the generator, and says why.
func refuses(t *testing.T, why string, wrong func()) {
	t.Helper()
	defer func() {
		if got := fmt.Sprint(recover()); !strings.Contains(got, why) {
			t.Error(why, ": ", got)
		}
	}()
	wrong()
}

// The checks of a graph and of names stop the generator.
func TestGraphRefuses(t *testing.T) {
	g, f := newGraph(), ifmaFile()
	in := func(lo, hi int64) *value { return g.arrives(0, same(lo, hi)) }
	across := func(x *value, store Mem) func() { // reads x after a store
		return func() { g.store(in(0, 1), store); g.add(x, x) }
	}
	later := func(old func(g *graph) *value) func() { // reads a value after its graph has been written
		return func() {
			g := newGraph()
			x := old(g)
			g.emit(f, nil)
			g.store(x, byteAt(0, RDI))
			g.emit(f, nil)
		}
	}
	for _, c := range []struct {
		why   string
		wrong func()
	}{
		{"a sum leaves", func() { g.add(in(0, math.MaxInt64), in(0, 1)) }},
		{"a sum leaves", func() { g.sub(in(0, 0), in(math.MinInt64, 0)) }},
		{"a shift leaves", func() { g.shl(in(math.MinInt64, 0), 1) }},
		{"may be negative", func() { g.shr(in(-1, 0), 1) }},
		{"52 bits", func() { g.mulLow(in(0, 0), in(0, 1<<52), in(0, 1)) }},
		{"may be negative", func() { g.mulHigh(in(0, 0), in(0, 1), in(-1, 1)) }},
		{"not a multiple", func() { g.lowUnder(in(0, 1), 8, g.constant(all(128))) }},
		{"not within", func() { within(element{in(0, 2)}, func(int) ranges { return same(0, 1) }) }},
		{"lanes without a value", func() { g.addIn(lane0, nil, in(0, 1), in(0, 1)) }},
		{"may be negative", func() { g.shr(g.op("VPSRLQ", 1, allLanes, nil, nil, in(0, 1), unknown), 1) }},
		{"overwritten", across(g.load(byteAt(0, RDI), same(0, 1)), byteAt(0, RDI))},
		{"overwritten", across(g.load(byteAt(64, RDI), same(0, 1)), byteAt(88, RDI))},
		{"overwritten", across(g.spread(byteAt(152, RDI), span{0, 1}), byteAt(128, RDI))},
		{"overwritten", across(g.pair(byteAt(184, RDI), same(0, 1)), byteAt(192, RDI))},
		{"<nil>", across(g.load(byteAt(256, RDI), same(0, 1)), byteAt(288, RDI))},
		{"<nil>", across(g.spread(byteAt(352, RDI), span{0, 1}), byteAt(320, RDI))},
		{"<nil>", across(g.load(byteAt(0, RSI), same(0, 1)), byteAt(0, RDI))},
		{"overwritten", across(g.spread(byteAt(400, RDI), span{0, 1}), byteAt(407, RDI))},
		{"<nil>", across(g.spread(byteAt(500, RDI), span{0, 1}), byteAt(508, RDI))},
		{"overwritten", across(g.pair(byteAt(600, RDI), same(0, 1)), byteAt(615, RDI))},
		{"<nil>", across(g.pair(byteAt(700, RDI), same(0, 1)), byteAt(716, RDI))},
		{"overwritten", across(g.load(byteAt(800, RDI), same(0, 1)), byteAt(831, RDI))},
		{"overwritten", across(g.load(byteAt(931, RDI), same(0, 1)), byteAt(900, RDI))},
		{"empty range", func() { g.load(byteAt(64, RDX), ranges{3: {1, 0}}) }},
		{"empty range", func() { in(1, 0) }},
		{"empty range", func() { argued(in(0, 1), func(int) span { return span{1, 0} }) }},
		{"six bytes", func() { g.sixBytes(byteMask, in(0, 1), in(0, 1), g.constant(all(-1<<63))) }},
		{"no pattern", func() { g.sixBytes(byteMask, in(0, 1), in(0, 1), in(0, 1)) }},
		{"K7 is taken", func() { ifma384.finish(newGraph(), f, &maskSet{1, 2, 3, 4, 5, 6, 7}, 7, nil) }},
		{"<nil>", func() { ifma384.finish(newGraph(), f, &maskSet{1, 2, 3, 4, 5, 6}, 6, nil) }},
		{"with an index", func() { g.store(in(0, 1), ptr(RDI).Idx(RAX, 1)) }},
		{"with an index", func() { g.load(ptr(RDI).Idx(RAX, 1), same(0, 1)) }},
		{"or a symbol", func() { g.store(in(0, 1), word(5)) }},
		{"two ranges", func() { g.load(byteAt(0, RDX), same(0, 1)); g.load(byteAt(0, RDX), same(0, 2)) }},
		{"arrive in one register", func() {
			g := newGraph()
			g.store(g.sub(g.arrives(0, same(0, 1)), g.arrives(0, same(0, 1))), byteAt(0, RDI))
			g.emit(f, nil)
		}},
		{"forms lacks", func() { g := newGraph(); g.store(g.sar(g.constant(all(1)), 1), at(0, RDI)); g.emit(f, nil) }},
		{"another graph", func() { g := newGraph(); g.store(in(0, 1), byteAt(0, RDI)); g.emit(f, nil) }},
		{"has been written", later(func(g *graph) *value { return g.arrives(0, same(0, 1)) })},
		{"has been written", later(func(g *graph) *value { return g.load(byteAt(0, RSI), same(0, 1)) })},
		{"has been written", later(func(g *graph) *value { x := g.zero(); g.store(x, byteAt(0, RDI)); return x })},
		{"the headers have no", func() { layout("NONE") }},
		{"no instruction", func() { code("SLOT") }},
		{"no instruction", func() { machine(f, x86Field{units: map[string]string{"FIL": "mov"}}) }},
		{"the code of END", func() { counted(enums([]byte("enum { END = 2, CHECK }"))) }},
		{"the first codes", func() { counted(enums([]byte("enum { NOP, END, CHECK }"))) }},
		{"the first codes", func() { counted(enums([]byte("enum { END, NOP, CHECK }"))) }},
		{"made twice", func() { places([]round{{"a a _ _", "x x _ _", "x x _ _"}}) }},
		{"lacks a factor", func() { places([]round{{"a _ _ _", "x _ _ _", "_ _ _ _"}}) }},
		{"lacks a factor", func() { places([]round{{"a _ _ _", "_ _ _ _", "x _ _ _"}}) }},
		{"four lanes", func() { places([]round{{"a _ _", "x _ _ _", "x _ _ _"}}) }},
		{"four lanes", func() { places([]round{{"a _ _ _", "x _ _ _ _", "x _ _ _"}}) }},
		{"four lanes", func() { places([]round{{"a _ _ _", "x _ _ _", "x _ _ _ _"}}) }},
		{"has no place", func() { placeOf(places(stepRounds), "DD") }},
	} {
		refuses(t, c.why, c.wrong)
	}
}

// Graphs that read other values or places have other shapes.
func TestShape(t *testing.T) {
	seen := map[string]bool{}
	for _, c := range [][3]int{{0, 0, 1}, {0, 1, 0}, {0, 1, 1}, {32, 1, 1}} {
		g := newGraph()
		x := []*value{g.shl(g.load(byteAt(c[0], RSI), same(0, 1)), 1), g.shl(g.arrives(0, same(0, 1)), 1)}
		g.sub(x[c[1]], x[c[2]])
		shape := fmt.Sprint(g.shape())
		if seen[shape] {
			t.Error(c)
		}
		seen[shape] = true
	}
}

// pick in C subtracts from the same limbs as SCAN.
func TestNegation(t *testing.T) {
	text, err := os.ReadFile("c/ifma.c")
	if err != nil {
		t.Fatal(err)
	}
	for _, p := range []*ifmaField{ifma384, ifma521} {
		var limbs []string
		for _, x := range p.negation {
			limbs = append(limbs, fmt.Sprintf("%#x", x))
		}
		if !strings.Contains(strings.Join(strings.Fields(string(text)), ""), "{"+strings.Join(limbs, ",")+"}") {
			t.Error(p.name)
		}
	}
}
