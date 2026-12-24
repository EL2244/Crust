package main

import (
	"fmt"
	"slices"
	"strings"
	"testing"
)

// refuses fails unless f panics with the text given.
func refuses(t *testing.T, text string, f func()) {
	t.Helper()
	defer func() {
		if r := fmt.Sprint(recover()); !strings.Contains(r, text) {
			t.Errorf("want %q, have %s", text, r)
		}
	}()
	f()
}

// The check refuses one element more than rounds take.
func TestCheck(t *testing.T) {
	for _, c := range []struct {
		curve
		round
		text string
	}{
		{p521, round{"heavy pair", "a+2b+c", "d", ""}, "product 0, NEON false: carry"},
		{p521, round{"heavy word", "a a a+2b+c", "d d d", ""}, "product 2, NEON false: carry"},
		{p521, round{"light pair", "a", "d-e", ""}, "product 0, NEON true: half"},
		{p521, round{"light pair, second", "a a", "d d-e", ""}, "product 1, NEON true: half"},
		{p521, round{"light word", "a a a", "d d d-e", ""}, "product 2, NEON false: factor"},
		{p521, round{"addend", "a+2b", "d", "4e"}, "product 0, NEON false: carry"},
		{p521, round{"square", "a a a-b-c a", "d d a-b-c d", ""}, "product 2, NEON false: carry"},
		{p384, round{"light pair", "a", "y+y", ""}, "product 0, NEON false: factor"},
		{p384, round{"light word", "a a a", "d d a-b-c-d", ""}, "product 2, NEON true: factor"},
		{p384, round{"an addend in four", "a a a a", "d d d d", "e 0 0 0"}, "four takes no addend"},
		{p521, round{"no square", "a a a a", "d d d d", ""}, "squares the third"},
	} {
		refuses(t, c.text, func() { c.check(c.round) })
	}
}

// Each unit here breaks one rule: halves of limbs fit 32 bits, what has a sign fits 64, high sums do not saturate, and
// results are limbs.
func TestCheckOfForms(t *testing.T) {
	from := func(lo, hi int64) *value { return &value{form: number(between(lo, hi)), top: number(between(0, 1))} }
	large := func(bits int) *value { return from(0, 1<<bits) }
	s := &stream{pair: true}
	over := s.shl(large(62), 1)
	for _, c := range []struct {
		text string
		unit func() *value
	}{
		{"half", func() *value { return s.times("", nil, large(31), large(1)) }},
		{"half", func() *value { return s.times("", nil, large(1), large(31)) }},
		{"half", func() *value { return s.times("2", nil, large(1), s.swapped(large(31))) }},
		{"half", func() *value { return s.halves([]*value{large(55)}, 24)[0] }},
		{"factor", func() *value { return s.mulHigh(nil, over, large(1)) }},
		{"factor", func() *value { return s.mulHigh(nil, large(1), over) }},
		{"high product", func() *value { return s.mulHigh(nil, from(-1<<63, 0), from(-1<<63, 0)) }},
		{"high sum", func() *value { return s.mulHigh(s.add(large(62), large(61)), large(62), large(62)) }},
		{"high sum", func() *value { return s.mulHigh(over, from(-1<<62, -1<<62), from(1<<62, 1<<62)) }},
		{"carry", func() *value { return s.addSar(large(1), over, 32) }},
		{"form", func() *value { return s.xor(large(1), large(1)) }},
		{"form", func() *value { return s.mulLow(nil, s.xor(large(1), large(1)), large(1)) }},
		{"form", func() *value { return s.mulLow(nil, large(1), s.xor(large(1), large(1))) }},
		{"result", func() *value { return over }},
		{"limb 0", func() *value { return large(49) }},
		{"limb 0", func() *value { return from(-1<<45, 0) }},
	} {
		refuses(t, c.text, func() { p384.leaves("", func() []*value { return []*value{c.unit()} }) })
	}
}

// The spans that the check gives each instruction, and those from which it starts.
func TestSpans(t *testing.T) {
	from := func(lo, hi int64) *value { return &value{form: number(between(lo, hi))} }
	s, word := &stream{pair: true}, &stream{}
	x, y, z := from(-3, 5), from(-7, 11), from(-100, 1000)
	p, q := from(-3, 5).halved(x.form, from(1, 2).form), from(-7, 11).halved(y.form, from(10, 40).form)
	sum, difference, cut, centred := s.add32(p, q), s.sub32(p, q), s.halves([]*value{z}, 4)[0], s.centred([]*value{z}, 4)[0]
	const fresh, limb, half = 1 << 44, 1<<48 + 1<<44, 1 << 57
	for i, c := range []struct {
		form
		lo, hi int64
	}{
		{s.constant(12).form, 12, 12},
		{word.constant(12).form, 12, 12},
		{s.add(x, y).form, -10, 16},
		{s.sub(x, y).form, -14, 12},
		{s.sub(s.add(x, y), x).form, -7, 11},
		{s.and(x, s.constant(7)).form, 0, 7},
		{s.addShl(x, y, 1).form, -17, 27},
		{s.subShl(x, y, 1).form, -25, 19},
		{word.subShl(x, y, 1).form, -25, 19},
		{s.addSar(x, y, 1).form, -7, 10},
		{s.join32(x, y).form, -1 << 63, 1<<63 - 1},
		{s.mulLow(nil, x, y).form, -35, 55},
		{s.mulLow(nil, from(-5, 3), from(-11, 7)).form, -35, 55},
		{s.mulLow(nil, from(-5, 3), from(-7, 11)).form, -55, 35},
		{s.mulLow(nil, from(-3, 5), from(-11, 7)).form, -55, 35},
		{s.mulLow(z, x, y).form, -135, 1055},
		{sum.form, -10, 16}, {sum.top, 11, 42},
		{difference.form, -14, 12}, {difference.top, -39, -8},
		{cut.form, 0, 15}, {cut.top, -7, 62},
		{centred.form, -8, 7}, {centred.top, -6, 63},
		{s.joined(x, y, nil, 4).form, -3, 245},
		{p384.given("a")[7].form, -fresh, limb},
		{p384.given("v")[0].form, -limb, limb},
		{p384.given("y")[0].form, -limb, limb},
		{p384.given("a-b")[0].form, -fresh - limb, limb + fresh},
		{p384.given("-4a")[0].form, -4 * limb, 4 * fresh},
		{p384.given("0")[0].form, 0, 0},
		{p521.given("a")[7].form, -half - 128, half + 128},
		{p521.given("a")[8].form, -half/2 - 128, half/2 + 128},
		{p521.given("^a")[0].form, -half, half - 1},
		{p521.given("^a")[1].form, -half - 1, half},
		{p521.given("^2a")[0].form, -half - 2, half + 1},
		{p521.given("^4a")[0].form, -half - 2, half + 1},
		{p521.given("^4a")[1].form, -half - 2, half + 1},
		{p521.given("^4a")[8].form, -half - 2, half + 1},
	} {
		if have, want := c.fits(64, "span"), between(c.lo, c.hi); have.lo.Cmp(want.lo) != 0 || have.hi.Cmp(want.hi) != 0 {
			t.Error("row ", i, ": ", have.lo, " to ", have.hi)
		}
	}
}

func TestAllChecked(t *testing.T) {
	for _, c := range []curve{p384, p521} {
		carry, sum := c.carry, false
		c.carry = func(s *stream, sums []*value) []*value {
			sum = sum || checking
			return carry(s, sums)
		}
		checked = nil
		c.subroutines()
		c.double()
		c.steps()
		if !sum {
			t.Error(c.name, ": sum")
		}
		for _, r := range slices.Concat([]round{{out: "run"}}, doubling, stepping) {
			if !slices.Contains(checked, r.out) {
				t.Error(c.name, ": ", r.out)
			}
		}
	}
}
