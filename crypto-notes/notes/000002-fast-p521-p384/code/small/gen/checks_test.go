package main

import (
	"math/big"
	"os"
	"path/filepath"
	"regexp"
	"testing"
)

// Each routine asks whether its row in c/routines.h has the stack that it takes.
func TestRoutinesAskForStack(t *testing.T) {
	here, _ := os.Getwd()
	rows := source("c/routines.h")
	os.Chdir(t.TempDir())
	defer os.Chdir(here)
	os.Mkdir("c", 0o755)
	names, _ := filepath.Glob(here + "/c/*")
	for _, name := range append(names, here+"/asm", here+"/gen") {
		if short, _ := filepath.Rel(here, name); short != "c/routines.h" {
			os.Symlink(name, short)
		}
	}
	for row, write := range map[string]func(*file){"384_base_adx": routines384x, "384_times_adx": routines384x, "521avx2_times": timesAVX2,
		"521_times_adx": times521x, "384_open_base": openRoutines, "384_open_times": openRoutines} {
		os.WriteFile("c/routines.h", regexp.MustCompile("(R\\("+row+",.*, )\\d+\\)").ReplaceAll(rows, []byte("${1}4096)")), 0o644)
		refuses(t, "too little stack for fastp"+row, func() { write(x86File()) })
	}
}

// The routines go through their exceptional cases: another order of the group, or places that can meet, stop them.
func TestRoutinesCheckExceptions(t *testing.T) {
	num := big.NewInt
	with := func(x **big.Int, y *big.Int, why string, write func()) {
		t.Helper()
		kept := *x
		defer func() { *x = kept }()
		*x = y
		refuses(t, why, write)
	}
	more := func(x *big.Int) *big.Int { return new(big.Int).Add(x, num(2)) }
	with(&lanes521.group, more(lanes521.group), "the last addition", func() { windowed(ifmaFile()) })
	with(&special384, more(special384), "the last addition", func() { times384Routine(ifmaFile()) })
	column := new(big.Int) // the state before the last column, with all signs plus
	for j := range 4 {
		column.Add(column, new(big.Int).Sub(new(big.Int).Lsh(num(1), uint(96*j+92)), new(big.Int).Lsh(num(1), uint(96*j))))
	}
	with(&lanes384.group, column, "a step can fail", func() { noStepFails384(special384) })
	with(&wide521.group, new(big.Int).Lsh(num(1), 521), "R can be T", func() { combWide() })
	leaf := new(big.Int)
	places, _ := shape521.teeth(0, 0)
	for _, at := range (signs{places}).up(-shape521.below(0, 0))[0] {
		leaf.SetBit(leaf, at, 1)
	}
	with(&shape521.group, leaf, "a step can fail", func() { shape521.entries(&program{laneField: lanes521}) })
	m, at := &program{laneField: lanes521}, func(place int) pointPair { return pointPair{of: signs{{place}}} }
	refuses(t, "a step can fail", func() { m.twicePlus(at(0), at(0), nil, nil) })
	refuses(t, "a step can fail", func() { m.twicePlus(at(0), at(1), nil, nil) })
	refuses(t, "a step can fail", func() { m.chord(at(0), at(0), nil, nil, nil) })
	refuses(t, "a step can fail", func() { signs{{9}, {9}, {9}, {0, 4}}.joins(1, num(17)) })
	refuses(t, "a step can fail", func() { signs{{9}, {2}, {9}, {0}}.joins(1, num(1016)) })

	teeth := shape521.teeth
	for why, moved := range map[string]func(leaf, lane int) bool{
		"the table lacks": func(leaf, lane int) bool { return leaf == 0 && lane == 2 },
		"do not tile":     func(leaf, _ int) bool { return shape521.set(leaf) == 0 },
	} {
		shape521.teeth = func(leaf, lane int) ([]int, int) {
			p, first := teeth(leaf, lane)
			p[len(p)-1] += oneIf(moved(leaf, lane))
			return p, first
		}
		refuses(t, why, func() { lanesComb521() })
	}
	shape521.teeth = teeth

	combs384[0].first++
	refuses(t, "the teeth miss", func() { routines384x(x86File()) })
	combs384[0].first--
}

// What one piece of text hands to the next has to lie in the ranges that the next one counts on.
func TestHandOversRefuse(t *testing.T) {
	const outside = "is not within"
	large := func(g *graph) *value { return g.arrives(nothing, same(0, 1<<60)) }
	small := func(g *graph) *value { return g.arrives(nothing, same(0, 1)) }
	g := &rows{graph: newGraph()}
	row, fine := limbRow{large(g.graph), large(g.graph), large(g.graph)}, limbRow{small(g.graph), small(g.graph), small(g.graph)}
	refuses(t, outside, func() { g.put(rowX, row) })
	refuses(t, outside, func() { g.hand(fine, row) })
	half := halfRows{row[0], row[1]}
	refuses(t, outside, func() { line384{g}.hand(half, half, half) })
	refuses(t, outside, func() { ifma384.finish(g.graph, ifmaFile(), new(maskSet), 0, element{row[0]}) })
	for _, p := range []*laneField{lanes384, lanes521} {
		for _, result := range []func(m *program, x sum) *waiting{
			func(m *program, x sum) *waiting { return m.sqr(x)[0].waiting },
			func(m *program, x sum) *waiting { return m.hold(x.by(2), firstFactor) },
			func(m *program, x sum) *waiting { return m.hold(x.by(2), carriedSum) },
		} {
			y := result(&program{laneField: p}, p.given(0, p.product))
			y.by.graph(newGraph())
			y.limbs[1].hi /= 2
			refuses(t, outside, func() { y.by.graph(newGraph()) })
		}
	}

	chain := func(wrong func(c *chain521)) func() {
		return func() { c := newChain521(x86File()); c.open(); wrong(c) }
	}
	beyond := fullWords.times(2)
	refuses(t, outside, chain(func(c *chain521) { c.carryTo("Y", asFirst, c.takeWords(beyond)) }))
	refuses(t, outside, chain(func(c *chain521) { c.toSquared("Y", c.takeWords(beyond)) }))
	refuses(t, outside, chain(func(c *chain521) { c.takeColumns(30, widestColumns(29)); c.closeTo("Y", asFirst) }))
	u := int64(unit58)
	last := func(x int64) box { b := upTo(1, 1, 1, 1); b[8] = between(0, x); return b }
	refuses(t, outside, func() { b := last(8 * u); columnsOf(last(1), &b) })
}
