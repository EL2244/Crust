package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

type refusal struct {
	why   string
	wrong func()
}

func refusesAll(t *testing.T, list []refusal) {
	t.Helper()
	for i, c := range list {
		t.Run(fmt.Sprint(i), func(t *testing.T) { refuses(t, c.why, c.wrong) })
	}
}

// while runs write with y in the place of x.
func while[T any](x *T, y T, write func()) func() {
	return func() {
		defer func(old T) { *x = old }(*x)
		*x = y
		write()
	}
}

func chainOf(use func(c *chain521)) func() {
	return func() { c := newChain521(x86File()); c.open(); use(c) }
}

// onlyWord is zero but for word i.
func onlyWord(i int, lo, hi int64) box {
	b := upTo(0, 0, 0, 0)
	b[i] = between(lo, hi)
	return b
}

func TestBlocksRefuse(t *testing.T) {
	stores := func(at int) func() {
		return chainOf(func(c *chain521) {
			for range timedFrom {
				c.put(c.zero(), byteAt(at, RDI))
			}
			c.end()
		})
	}
	zeros := func(n int) func() {
		return chainOf(func(c *chain521) {
			var x []*datum
			for range n {
				x = append(x, c.zero())
			}
			for _, x := range x {
				c.put(x, ptr(RDI))
			}
			c.end()
		})
	}
	m := wordAt(ptr(RDI), 0)
	refusesAll(t, []refusal{
		{"another block", chainOf(func(c *chain521) { x := c.zero(); c.open(); c.leave(x, Y0) })},
		{"<nil>", zeros(16)},
		{"no register is free", zeros(17)},
		{"AX is in use", chainOf(func(c *chain521) {
			x := c.arrives(RAX, naught(1))
			c.wideSigned(nil, nil, m, m)
			c.put(x, ptr(RDI))
			c.end()
		})},
		{"AX is in use", chainOf(func(c *chain521) { c.wideSigned(c.arrives(RAX, naught(1)), c.arrives(RCX, naught(1)), m, m); c.end() })},
		{"in one register", chainOf(func(c *chain521) { c.leave(c.zero(), Y3); c.leave(c.zero(), Y3); c.end() })},
		{"<nil>", stores(224)},
		{"crosses a border", stores(225)},
	})
}

func TestChain521Refuses(t *testing.T) {
	const outside = "is not within"
	around := func(change func(c *chain521)) func() {
		return chainOf(func(c *chain521) { c.forms["h*"], c.forms["y*"] = asFirst, asSquared; change(c); c.around("Y1") })
	}
	less := func(b box, i int) box { b[i] = b[i].plus(between(0, -1)); return b }
	// ends writes the result with word i of X up to most.
	ends := func(i int, most int64) func() {
		return chainOf(func(c *chain521) {
			c.writeDoubling()
			c.f.begin("trial")
			c.holds["F"] = carried521
			for _, name := range []string{"X1", "X1" + asWords, "X3" + asWords} {
				b := either
				b[i] = between(0, most)
				c.holds[name] = b
			}
			c.chain(0, 0, local(0))
		})
	}
	list := []refusal{
		{"<nil>", around(func(*chain521) {})},
		{outside, around(func(c *chain521) { c.holds["H1"] = closed.times(2) })},
		{"does not follow", around(func(c *chain521) { c.place["H1"] += 256 })},
		{"two forms", chainOf(func(c *chain521) { c.as("a", asFirst); c.as("a", asSecond) })},
		{"two ways", chainOf(func(c *chain521) { c.byBP = true; c.slot("Y0") })},
		{"before it is written", chainOf(func(c *chain521) { c.box("a") })},
		{outside, while(&closed, less(closed, 2), chainOf((*chain521).writeEndings))},
		{outside, while(&carried521, upTo(unit58, unit58, unit58, unit58), chainOf((*chain521).writeEndings))},
		{outside, chainOf(func(c *chain521) {
			c.writeDoubling()
			c.f.begin("trial")
			c.holds["y*"] = closed
			c.once("Y0", func(func(string)) {})
		})},
		{"runs into the entries", while(&pairsOfY, pairsOfY, func() {
			for i := range 100 {
				pairsOfY = append(pairsOfY, fmt.Sprint(i))
			}
			timesAVX2(x86File())
		})},
	}
	for i := range 9 {
		list = append(list, refusal{"<nil>", ends(i, 1<<62-1)}, refusal{outside, ends(i, 1<<62)})
	}
	refusesAll(t, list)
	// The rows of finish are multiples of p above what a product leaves.
	c := newChain521(x86File())
	while(&closed, less(closed, 6), func() {
		refuses(t, fmt.Sprintf("%s [0x0, %#x]", outside, upToRows(rowsOfFinish())[6].hi), c.writeDoubling)
	})()
}

// columnsOf takes words up to its limits, and none beyond.
func TestColumnsHaveLimits(t *testing.T) {
	const outside = "is not within"
	none := upTo(0, 0, 0, 0)
	var list []refusal
	limit := func(most int64, columns func(high int64)) {
		list = append(list, refusal{"<nil>", func() { columns(most) }}, refusal{outside, func() { columns(most + 1) }})
	}
	for i := range 9 {
		limit(1<<(31-oneIf(i >= 5))-1<<29, func(h int64) { columnsOf(onlyWord(i, -h<<29, 0), nil) })
		limit(1<<(31-oneIf(i >= 5))-1, func(h int64) { columnsOf(onlyWord(i, 0, h<<29), nil) })
		limit(1<<(32-oneIf(i >= 1))-1<<29, func(h int64) { columnsOf(onlyWord(i, 0, h<<29), &none) })
		limit(1<<32-1<<29, func(h int64) { b := onlyWord(i, 0, h<<29); columnsOf(none, &b) })
	}
	halves := func(low, middle, high extent) box { return box{low, low, low, low, middle, high, high, high, high} }
	limit(1<<59-1, func(x int64) { // column 8 stays below 2^122
		a, b := upTo(x, 1<<59, 1<<59, 0), upTo(0, 1<<60, 1<<60, 1<<60)
		columnsOf(a, &b)
	})
	limit(0, func(x int64) { columnsOf(halves(between(0, 1<<60-1), between(0, x<<31), between(0, 1<<58)), nil) })
	limit(0, func(x int64) { columnsOf(halves(between(-1<<59-x<<40, 0), between(0, 0), between(0, 1<<59-1)), nil) })
	refusesAll(t, list)
}

// The steps of split521.go that state a range give that of their results.
func TestSplitRanges(t *testing.T) {
	is := func(what string, got, want []extent) {
		if !slices.EqualFunc(got, want, func(a, b extent) bool { return a.lo.Cmp(b.lo) == 0 && a.hi.Cmp(b.hi) == 0 }) {
			t.Error(what)
		}
	}
	boxIs := func(what string, got, want box) { is(what, got[:], want[:]) }
	c := newChain521(x86File())
	c.open()
	boxIs("halve", c.halve(c.takeWords(upTo(6, 6, 6, 6))).box(), upTo(3+1<<57, 3+1<<57, 3+1<<57, 3+1<<56))
	is("zero", c.zero().r, alike4(0, 0))
	for i := range 9 {
		c.holds["a"] = onlyWord(i, 1, 2)
		boxIs("eight", c.eight("a", asFirst).box(), onlyWord(i, 8, 16))
		name := fmt.Sprint(i)
		c.holds["b"] = onlyWord(i, 1, 2)
		c.difference(name, c.takeWords(upTo(0, 0, 0, 0)), "b")
		boxIs("difference", c.box(name), onlyWord(i, -2, -1))
	}
	// Twice what lies above column 8, and its top bit, take word 0 from 2^58 − 1 to 2^58.
	zero := c.takeWords(upTo(0, 0, 0, 0))
	for _, e := range []ending{{}, {terms: &zero}} {
		first := append(alike4(unit58-11, unit58-11)[:1], naught(3)...)
		c.takeColumns(29, [7][]extent{first, naught(4), naught(4), naught(4), naught(4), {word64}, alike4(5, 5)[:1]})
		got := c.close(e).box()
		is("close", []extent{got[1], got[8]}, []extent{between(0, unit58), between(0, unit58-2)})
	}
}

func TestWindowsRefuse(t *testing.T) {
	quadOf := func(most, held [4]int64) *quad { return &quad{most: most, held: held, at: quadsOf} }
	whole := func(most, held int64) four {
		q := quadOf(all(most), all(held))
		return four{q.lane(0), q.lane(1), q.lane(2), q.lane(3)}
	}
	pass := func(empty int64, to int, carried bool) func() {
		x := four{quadOf([4]int64{1}, [4]int64{1, empty}).lane(0)}
		return func() { pass521v(&laneLoop{file: x86File()}, []four{x}, []int{to}, []bool{carried}) }
	}
	program := func(write func(m *laneProgram)) func() {
		return func() { m := new(laneProgram); write(m); m.run(x86File(), 0) }
	}
	entries := func(in ...four) func() {
		return program(func(m *laneProgram) { m.do(&deed{kind: "entries", in: in}) })
	}
	units := func(lo, hi int64) func() {
		return while(&avx2521.loose, interval{lo, hi}, func() { f := x86File(); windowUnits(f, newChain521(f)) })
	}
	unit := whole(1, 1)
	refusesAll(t, []refusal{
		{"a column leaves", units(0, 3<<28)},      // in squares
		{"a factor leaves", units(-3<<27, 3<<27)}, // in products alone
		{"<nil>", func() { new(laneProgram).do(&deed{carried: true}, all(6)) }},
		{"too large to carry", func() { new(laneProgram).do(&deed{carried: true}, all(7)) }},
		{"<nil>", pass(6, 0, true)},
		{"too large to carry", pass(7, 0, true)},
		{"<nil>", pass(1, 0, false)},
		{"<nil>", pass(2, quadsOf, false)},
		{"too large for a factor", pass(2, 0, false)},
		{"too large for a factor", program(func(m *laneProgram) { m.mul(whole(1, 2), unit) })},
		{"<nil>", program(func(m *laneProgram) { m.mul(whole(2, 2), unit) })},
		{"<nil>", entries(whole(1, 3), unit, unit, unit)},
		{"an entry is too large", entries(whole(1, 4), unit, unit, unit)},
		{"an entry is too large", entries(unit, unit, unit, whole(1, 2))},
		{"whole quads", entries(four{unit[0]}, unit, unit, unit)},
		{"an entry is too large", program(func(m *laneProgram) {
			m.tables[0] = 4
			m.do(&deed{kind: "entries", in: []four{m.pick(0, false, []int{xOfP})[0], unit, unit, unit}})
		})},
	})
	if p := windows521v().point; p.most != [4]int64{1, 1, 1, 0} || p.held != all(1) {
		t.Error("the point is carried in all lanes")
	}
}

func TestWordsRefuse(t *testing.T) {
	const stops = "out of range: "
	gather := func(shares string) func() { return while(&gathers[0], shares, func() { gatherHalf(x86File(), 0) }) }
	state := func(more func(p *lines), text string) *lines {
		p := state521x("nu T h Y Z", "")
		more(p)
		p.run(text)
		return p
	}
	nothingMore := func(*lines) {}
	write := func(name string, more func(p *lines), text string) func() {
		return func() { write521x(x86File(), name, state(more, text), slotsAt521x, called521x) }
	}
	third := func(text string) func() {
		return func() { sumThird(x86File(), state(nothingMore, text).list[0], 0, nil, 0) }
	}
	lines384 := func(text string, then func(p *lines)) func() {
		return func() {
			p := newLines()
			p.pin("s r", 0, 48)
			p.given("s", upToP)
			p.row("x", 0, upToP)
			p.run(text)
			then(p)
		}
	}
	ranged := func(p *lines) { ranges384(p) }
	product := func(k fusion) func() {
		return func() { multiply(x86File(), k, from(ptr(RSI)), from(ptr(RCX)), from(ptr(R15)), ptr(RSP)) }
	}
	recoded := func(n uint64) func() {
		return while(&elliptic.P384().Params().N, new(big.Int).SetUint64(n), func() { recode(x86File(), 0, true) })
	}
	scan := func(planes int) func() { return func() { v := avx2384; v.planes = planes; v.scan(x86File()) } }
	rounds := func(fresh interval, loose int64) func() {
		return func() {
			v := avx2521
			v.fresh, v.loose = fresh, interval{-loose, loose}
			v.rounds(x86File(), []round{{"a b c d", "a b c d", "b b c d"}}, twiceRoom, nil)
		}
	}
	factor := func(least int64) func() {
		return func() {
			avx2Field{planes: 1, last: 1}.follower(interval{least, 0}, interval{}).follow(func(f *file) {
				f.VMOVDQU(at(0, RSI), Y8)
				f.VPMULDQ(at(0, RDX), Y8, Y9)
			})
		}
	}
	refusesAll(t, []refusal{
		{"the bias over u", while(&upShifts[0], 2, func() { constantsOpen(x86File()) })},
		{"the start of a sum", gather("c2-low u0+high")},
		{"the start of a sum", gather("c2+high u0+high")},
		{"the start of a sum", gather("c2+low u0-high")},
		{"the start of a sum", gather("c1+low c2+high")},
		{"after it was overwritten", write("", func(p *lines) { p.same("b", "h") }, "h = Y*Y; Y = b + Y")},
		{"for other lines", while(&orders, map[string][]int{"a": {0}}, write("a", nothingMore, "h = Y*Y"))},
		{"w has no place", write("", func(p *lines) { p.pin("w", nothing, 0); p.given("w", 0) }, "h = w*Y")},
		{"Z has no place", write("", nothingMore, "Z = Y*Y; h = Z + Y")},
		{stops, write("", nothingMore, "T := 2*Y*Y")},
		{stops, write("", nothingMore, "T := Y*Y + h")},
		{stops, write("", nothingMore, "T := Y")},
		{"nothing to take from", third("h = -Y")},
		{"a power of two", third("h = 3*Y*Y")},
		{"lacks an entry", while(&pairs521x, append(pairs521x[1:len(pairs521x):len(pairs521x)], pairs521x[1]), func() { multiples521x() })},
		{"lacks an entry", while(&pairs521x, append(slices.Clone(pairs521x), pairs521x[1]), func() { multiples521x() })},

		{"has no place", func() { newLines().given("a", 0) }},
		{"no formula", lines384("r", ranged)},
		{"no formula", lines384("r + s", ranged)},
		{"no formula", lines384("r = s +", ranged)},
		{stops, lines384("r = s*s*s", ranged)},
		{"its place in the order", lines384("W := s*s; r = s*x + W", (*lines).spread)},
		{"only plain products", lines384("W := s; r = s*x + W", ranged)},
		{"no code", lines384("r = 3*s", ranged)},
		{"no code", lines384("r = -s", ranged)},
		{stops, lines384("r = 2*s/2", ranged)},
		{"needs a register", lines384("r = s*x", func(p *lines) { (&writer384{file: x86File()}).write(p, nil, inPlace384) })},
		{"no registers", func() { rowOf(x86File(), spread384, 0, 0, from(ptr(RSI)), nil, true, []GPPhysical{RAX}) }},
		{"only plain products", product(fusion{wait: true, start: plusS})},
		{"only plain products", product(fusion{wait: true, minus: true})},
		{"after R15 has changed", product(fusion{square: true, start: plusS})},
		{"<nil>", recoded(1<<64 - 257)},
		{"plus a byte carries", recoded(1<<64 - 256)},
		{"routines.h lacks", func() { routineNamed("none") }},
		{"fill a register", while(&combs384, []comb384{{0, 7, 14, 3}, {98, 10, 13, 2}, {228, 6, 13, 0}, {306, 6, 13, 1}}, func() { routines384x(x86File()) })},
		{"no formula", func() { formula384x{"x y a b", "a b", "x", "a + a + b"}.check(2, 4) }},

		{"followed for avx2521sqr", func() {
			v, f := avx2521, x86File()
			v.square = func(g *file) { require(g == f, "followed for "+f.unit) }
			v.write(f)
		}},
		{"<nil>", scan(10)},
		{"or the registers", scan(11)},
		{"a carried factor", rounds(avx2521.fresh, centre29+31)},
		{"not loose", rounds(avx2521.fresh, centre29+32)},
		{"a carried factor", rounds(interval{-1<<31 - 1, 0}, unit521)},
		{"not loose", rounds(interval{-1 << 31, 0}, unit521)},
		{"a carried factor", rounds(interval{0, 1<<31 - centre29}, unit521)},
		{"<nil>", factor(-1 << 31)},
		{"factor leaves 32 bits", factor(-1<<31 - 1)},
	})
}

// A term states the rounding errors of the instruction that makes its high sum (the head of twosums.go).
func TestTermRanges(t *testing.T) {
	lanes, words := new(plan).sides()
	for s, rest := range map[*side]extent{lanes: between(-1<<58, 1<<58-1), words: between(0, 1<<59-1)} {
		x := s.raise(s.get(0, between(0, 1<<30)), 5-oneIf(s.vector))
		c := s.term(twoSums{}, x, s.get(16, between(0, 1<<30)))
		if fmt.Sprint(c.rest.lo, c.rest.hi, c.high.lo, c.high.hi) != fmt.Sprint(rest.lo, rest.hi, 0, 3) {
			t.Error(c.rest.lo, c.rest.hi, c.high.hi)
		}
	}
}
