//go:build !purego

package fastp

import (
	"slices"
	"testing"

	"fastp/internal/checkasm"
)

func init() {
	implementations = append(implementations,
		implementation{name: "P-384/words", p: implementations[0].p, newField: configs384[1].newField})
}

// The unit agrees with the elements' scan methods for every index of tables of every size.
func TestScan(t *testing.T) {
	table, r := make([]uint64, 9*256), seeded(t)
	for i := range table {
		table[i] = r.Uint64()
	}
	for size := 4; size <= 256; size += 4 {
		for i := range 2 * size {
			digits := [4]uint16{uint16(i), uint16(r.IntN(2 * size)), uint16(2*size - 1 - i), uint16(i^1) | mark}
			var got6, want6 [4]element384
			var got9, want9 [4]element521
			for k := 0; k < 9; k += 3 {
				scanThree(&got6[0][k%6], &table[4*(k%6)], 6, size/4, &digits)
				scanThree(&got9[0][k], &table[4*k], 9, size/4, &digits)
			}
			for j, d := range digits {
				want6[j].scan(table[:6*size], uint64(d&^mark>>1))
				want9[j].scan(table[:9*size], uint64(d&^mark>>1))
			}
			if got6 != want6 || got9 != want9 {
				t.Fatal("digits ", digits, " of ", size)
			}
		}
	}
}

// double and join agree with their references, and write only where they may.
func TestWordsChains(t *testing.T) {
	r := seeded(t)
	for range 300 {
		got, want := &words384{make(field384, 64)}, make(field384, 64)
		for i := range want {
			want.set(i, wordsOf(edgy(r, implementations[0].p)))
		}
		copy(got.field384, want)
		n, scratch := 1+r.IntN(4), vec{40, 24}
		got.double(vec{26, 8}, n)
		frame{want, 0}.double(vec{26, 8}, n)
		got.join(vec{2, 4}, vec{10, n}, vec{20, n}, scratch)
		frame{want, scratch.at}.steps(vec{2, 4}, vec{10, n}, vec{20, n})
		if !slices.Equal(got.field384[:26], want[:26]) || !slices.Equal(got.field384[30:40], want[30:40]) {
			t.Fatal(n, " turns")
		}
	}
}

// The callers of the units check the room that they are given.
func TestWordsBounds(t *testing.T) {
	f := &words384{make(field384, 32)[:16:16]}
	in, also, out := vec{0, 2}, vec{2, 2}, vec{15, 2}
	f.double(vec{8, 8}, 1)
	f.join(vec{0, 4}, vec{0, 1}, vec{1, 1}, vec{3, 13})
	for i, beyond := range []func(){
		func() { f.mul(out, in, also) }, func() { f.mul(in, out, also) }, func() { f.mul(in, also, out) },
		func() { f.add(out, in, also) }, func() { f.add(in, out, also) }, func() { f.add(in, also, out) },
		func() { f.sub(out, in, also) }, func() { f.sub(in, out, also) }, func() { f.sub(in, also, out) },
		func() { f.sqr(out, in) }, func() { f.sqr(in, out) },
		func() { f.double(vec{9, 8}, 1) },
		func() { f.join(vec{0, 4}, vec{0, 1}, vec{1, 1}, vec{4, 13}) },
		func() { f.join(vec{0, 4}, out, in, vec{3, 13}) },
		func() { f.join(vec{0, 4}, in, out, vec{3, 13}) },
	} {
		if !panics(beyond) {
			t.Error("no check in call ", i)
		}
	}
}

// Whatever the registers hold, the units leave the same words, and keep R18, R28 and R29.
func TestWordsABI(t *testing.T) {
	r, f := seeded(t), make(field384, 32)
	at := func(i int) uintptr { return address(&f[i]) }
	for name, args := range map[string][]uintptr{
		"mul": {at(0), at(8), at(16), 6, 3}, "sqr": {at(0), at(8), 6}, "add": {at(0), at(8), at(16), 6}, "sub": {at(0), at(8), at(16), 6},
		"double": {at(0), 2}, "steps": {at(0), at(16), at(24), 2},
	} {
		for i := range f {
			w := words{r.Uint64(), r.Uint64(), r.Uint64(), r.Uint64(), r.Uint64(), r.Uint64()}
			f.set(i, prime384.reduce(&w))
		}
		given, left := slices.Clone(f), [2]field384{}
		for j := range left {
			copy(f, given)
			got := checkasm.Call(checkasm.Entry("fastp."+name+"Words"), checkasm.Filled(r.Uint64), args...)
			if left[j] = slices.Clone(f); [3]uint64{got.General[18], got.General[28], got.General[29]} != [3]uint64(got.Masks[:]) {
				t.Error(name, " changes R18, R28 or R29")
			}
		}
		if !slices.Equal(left[0], left[1]) || slices.Equal(left[0], given) || !slices.Equal(left[0][16:], given[16:]) {
			t.Error(name, ": other words with other registers, none written, or an operand changed")
		}
	}
}
