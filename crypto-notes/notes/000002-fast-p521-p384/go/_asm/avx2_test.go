package main

import (
	"maps"
	"slices"
	"strings"
	"testing"
)

// refuses fails unless f panics with the text given.
func refuses(t *testing.T, text string, f func()) {
	t.Helper()
	if r := stops(f); !strings.Contains(r, text) {
		t.Errorf("want %q, have %s", text, r)
	}
}

// The products take the ranges that TestPairsProducts of the package tries, and no more at either end of a factor.
func TestFits(t *testing.T) {
	if pairs384.fresh != (limbRange{-1, 1}) || pairs521.fresh != (limbRange{0, 2}) || anyElement != (limbRange{-2, 2}) {
		t.Error("other ranges than in avx2_amd64.go")
	}
	for _, c := range []struct {
		pairs
		fit, large [][4]int
	}{
		{pairs384,
			[][4]int{{-4, 4, -4, 4}, {-2, 2, -8, 8}, {-1, 1, -17, 17}, {-17, 17, -1, 1}, {-63, 63, 0, 0}, {0, 0, -63, 63}},
			[][4]int{{-3, 0, -6, 0}, {-3, 0, 0, 6}, {0, 3, -6, 0}, {0, 3, 0, 6}, {-6, 0, -3, 0}, {-6, 0, 0, 3}, {0, 6, -3, 0}, {0, 6, 0, 3},
				{-64, 0, 0, 0}, {0, 64, 0, 0}, {0, 0, -64, 0}, {0, 0, 0, 64}}},
		{pairs521,
			[][4]int{{-12, 12, -5, 7}, {-9, 9, 0, 10}, {-9, 9, -10, 0}, {-12, 12, -7, 5}, {-12, 12, -6, 6}},
			[][4]int{{-13, 0, 0, 0}, {0, 13, 0, 0}, {0, 0, 0, 11}, {0, 0, -11, 0}, {0, 0, -4, 8}, {0, 0, -8, 4},
				{-12, 0, -8, 0}, {-12, 0, 0, 8}, {0, 12, -8, 0}, {0, 12, 0, 8}}},
	} {
		for i, r := range slices.Concat(c.fit, c.large) {
			if c.fits(limbRange{r[0], r[1]}, limbRange{r[2], r[3]}) != (i < len(c.fit)) {
				t.Error(c.name, r)
			}
		}
	}
}

// check adds up the ranges of terms, and goes round until they stop growing.
func TestCheck(t *testing.T) {
	var last [2]limbRange
	f := pairs{fresh: limbRange{-1, 3}, fits: func(a, b limbRange) bool {
		last = [2]limbRange{a, b}
		return true
	}}
	state := map[string]limbRange{"s": {-20, 0}, "t": {0, 20}, "u": {0, 1}, "v": {0, 1}}
	f.check([]pairRound{{"w v", "x x", "x x", "v u"}, {"u s t", "x x w-x", "x x u-v", "-0-1"}}, state)
	want := map[string]limbRange{"s": {-20, 3}, "t": {-1, 20}, "u": {-7, 5}, "v": {-8, 8}, "w": {-9, 11}}
	if !maps.Equal(state, want) || last != [2]limbRange{{-11, 13}, {-15, 13}} {
		t.Error(state, last)
	}
}

// The units are not written for factors that are too large, or for rounds that the loops cannot make.
func TestRefusals(t *testing.T) {
	load()
	scratchPlane, scratchWords = 10, 8
	vector(1)
	refuses(t, "beyond scratchWords", func() { vector(2) })
	f := pairs384
	refuses(t, "from one source", func() { f.rounds([]pairRound{{"a b", "-b -a", "a b", ""}}, nil) })
	refuses(t, "added to itself once", func() { f.rounds([]pairRound{{"a b", "a b", "a b", "0+0 _"}}, nil) })
	refuses(t, "added to itself once", func() { f.rounds([]pairRound{{"a b", "a b", "a b", "-0 _"}}, nil) })
	f.fits = func(a, b limbRange) bool { return false }
	for _, unit := range []func(){f.mul, f.double, f.step} {
		refuses(t, "too large", unit)
	}
}
