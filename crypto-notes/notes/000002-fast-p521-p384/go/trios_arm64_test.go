//go:build !purego

package fastp

import (
	"errors"
	"fmt"
	"math/big"
	"math/rand/v2"
	"os"
	"slices"
	"strings"
	"syscall"
	"testing"

	"fastp/internal/checkasm"
	"golang.org/x/sys/cpu"
)

var trioFormats = []*trioFormat{trios384(0), trios521(0)}

func init() {
	if hasSVE2() {
		trioFormats = append(trioFormats, trios384(1), trios521(1))
	}
	for i, format := range trioFormats {
		implementations = append(implementations, implementation{
			name: implementations[i%2].name + []string{"/neon", "/sve2"}[i/2], p: implementations[i%2].p, newField: format.newField,
			extreme: func(f field, i int, r *rand.Rand) *big.Int { return f.(*trios).extreme(i, 1, r) },
			inRange: func(f field, i int) bool { return f.(*trios).inRange(i) }})
	}
}

func (f *trios) most(k int) int64 {
	if f.limbs == 8 {
		return 1<<48 + 1<<44
	}
	return 1<<(57-k/8) + 1<<7
}

func (f *trios) inRange(i int) bool {
	for k := range f.limbs {
		if x := int64(f.w.planes[k][i]); max(x, -x) > f.most(k) {
			return false
		}
	}
	return true
}

// large returns limbs at or near the largest times the weight, often of one sign, and their value.
func (f *trios) large(weight int64, r *rand.Rand) (l [9]uint64, x *big.Int) {
	signs, near := r.Uint32(), r.IntN(3)
	if near == 0 {
		signs = -(signs & 1)
	}
	x = new(big.Int)
	for k := f.limbs - 1; k >= 0; k-- {
		limb := (f.most(k) - [3]int64{0, r.Int64N(2), r.Int64N(1 << 30)}[near]) * weight * (1 - 2*int64(signs>>k&1))
		l[k] = uint64(limb)
		x.Lsh(x, uint(38+10*(f.limbs-7))).Add(x, big.NewInt(limb))
	}
	return l, x
}

func (f *trios) extreme(i int, weight int64, r *rand.Rand) *big.Int {
	l, x := f.large(weight, r)
	for k := range f.limbs {
		f.w.planes[k][i] = l[k]
	}
	return x
}

// The subroutine three takes what the rounds give it, in all places: a heavy factor of three elements without an
// addend, or of one with an addend of four.
func TestThree(t *testing.T) {
	r := seeded(t)
	for i, format := range trioFormats {
		f, p := format.newField(16).(*trios), implementations[i%2].p
		for turn := range 50000 {
			var want [3]words
			for e := range want {
				l, x := f.large(int64(turn%2*4), r)
				for k := range f.limbs {
					f.w.aside[4*k+e] = l[k]
				}
				x.Add(x, new(big.Int).Mul(f.extreme(e, int64(3-turn%2*2), r), f.extreme(3+e, 1, r)))
				want[e] = wordsOf(x.Mod(x, p))
			}
			f.mul(vec{8, 3}, vec{0, 3}, vec{3, 3})
			for e := range want {
				if f.get(8+e) != want[e] || !f.inRange(8+e) {
					t.Fatalf("format %d, place %d", i, e)
				}
			}
		}
	}
}

// double and join agree with their references, from large limbs on, and write only where they may.
func TestTrioChains(t *testing.T) {
	r := seeded(t)
	for i, format := range trioFormats {
		f, o := format.newField(65).(*trios), bigField{implementations[i%2].p, make([]big.Int, 65)}
		for range 300 {
			for e := range 65 {
				o.w[e].Mod(f.extreme(e, 1, r), o.p)
			}
			for _, e := range []int{2, 3, 4, 5, 40, 41, 42, 43} {
				for k := range f.limbs {
					if x := int64(f.w.planes[k][e]); f.limbs == 8 && x < 0 { // as products leave them
						f.w.planes[k][e] += 1 << 48
					}
				}
				o.set(e, f.get(e))
			}
			n, scratch := 1+r.IntN(4), vec{40, 24}
			if r.IntN(2) == 0 {
				f.double(vec{36, 16}, n)
				frame{o, 0}.double(vec{36, 16}, n)
				f.mov(vec{2, 4}, vec{40, 4})
				o.mov(vec{2, 4}, vec{40, 4})
				scratch = vec{36, 16}
			} else {
				f.set(zero.at, words{})
				o.set(zero.at, words{})
				o.mov(vec{9, 1}, zero)
				f.join(vec{2, 4}, vec{10, n}, vec{20, n}, scratch)
				frame{o, scratch.at}.steps(vec{2, 4}, vec{10, n}, vec{20, n})
			}
			for e := range 65 {
				if (e < scratch.at || e >= scratch.at+scratch.n) && (f.get(e) != o.get(e) || !f.inRange(e)) {
					t.Fatalf("format %d, element %d", i, e)
				}
			}
			if [36]uint64(f.w.aside[:]) != [36]uint64{} {
				t.Fatal("the addend is not zero")
			}
		}
	}
}

// Products beyond a run go to the spare elements, which f.clear wipes, and nowhere else behind the capacity. The units
// for SVE2 are the ones that run if the flag is set: they spill other words than those for NEON.
func TestTrioPaths(t *testing.T) {
	r := seeded(t)
	for i, format := range trioFormats {
		f := format.newField(32).(*trios)
		for e := range 32 {
			f.extreme(e, 1, r)
		}
		for n := 1; n < 7; n++ {
			f.mul(vec{0, n}, vec{8, n}, vec{16, n})
			f.mul(vec{0, n}, vec{8, n}, vec{16, 1})
		}
		for k := range f.w.planes {
			if slices.ContainsFunc(f.w.planes[k][32:spareTrio], func(x uint64) bool { return x != 0 }) {
				t.Error("format ", i, ": a write behind the capacity")
			}
		}
		for name, call := range map[string]func(f *trios){
			"three": func(f *trios) { f.mul(vec{0, 3}, vec{8, 3}, vec{16, 3}) },
			"four":  func(f *trios) { f.double(vec{0, 16}, 1) },
		} {
			clear(f.w.aside[:])
			neon := *f
			neon.w.sve = 0
			call(f)
			if call(&neon); slices.Equal(f.w.aside[:180], neon.w.aside[:180]) != (f.w.sve == 0) { // the last words hold addresses
				t.Error("format ", i, ": ", name, " does not follow the flag")
			}
		}
	}
}

// Whatever the registers hold, the units leave the same words, and keep R18, R28 and R29.
func TestTrioABI(t *testing.T) {
	r := seeded(t)
	table, digits := make([]uint64, 72), []uint16{1, 6, 3, mark | 4}
	for i := range table {
		table[i] = r.Uint64() >> 20
	}
	escaped = []any{table, digits}
	for i, format := range trioFormats {
		f := format.newField(64).(*trios)
		for e := range 64 {
			f.extreme(e, 1, r)
		}
		for name, args := range map[string][]uintptr{
			"products": {0, 10, 20, 7, 1}, "sum": {0, 10, 20, 7, 0}, "move": {0, 10, 7, 1}, "double": {0, 2}, "steps": {0, 30, 40, 2},
			"scan": {0, address(&table[0]), uintptr(8 * f.limbs), 72, address(&digits[0]), 4, 4, 1},
		} {
			var left [2]trioSpace
			w := new(trioSpace)
			for j := range left {
				*w = f.w
				got := checkasm.Call(checkasm.Entry("fastp."+name+implementations[i%2].name[2:]), checkasm.Filled(r.Uint64),
					append([]uintptr{address(w)}, args...)...)
				if [3]uint64{got.General[18], got.General[28], got.General[29]} != [3]uint64(got.Masks[:]) {
					t.Error(name, " changes R18, R28 or R29")
				}
				left[j] = *w
			}
			if left[0] != left[1] || left[0].planes == f.w.planes {
				t.Error(name, ", format ", i, ": other words with other registers, or none written")
			}
		}
	}
}

func BenchmarkTrios(b *testing.B) {
	r := rand.New(rand.NewPCG(1, 2))
	for i, format := range trioFormats {
		f := format.newField(400).(*trios)
		for e := range 400 {
			f.extreme(e, 1, r)
		}
		for name, run := range map[string]func(){
			"mul90":     func() { f.mul(vec{0, 90}, vec{100, 90}, vec{200, 90}) },
			"double100": func() { f.double(vec{0, 16}, 100) },
			"join100":   func() { f.join(vec{0, 4}, vec{100, 100}, vec{210, 100}, vec{20, 24}) },
		} {
			b.Run(implementations[i%2].name+[]string{"/neon/", "/sve2/"}[i/2]+name, func(b *testing.B) {
				for b.Loop() {
					run()
				}
			})
		}
	}
}

// The choice of fields follows the processor, whose maker is the one that the system names.
func TestTrioChoice(t *testing.T) {
	info, _ := os.ReadFile("/proc/cpuinfo")
	if _, after, ok := strings.Cut(string(info), "CPU implementer"); ok && cpu.ARM64.HasCPUID {
		var want uint64
		if _, _ = fmt.Sscanf(after, " : 0x%x", &want); implementer() != want {
			t.Errorf("implementer %#x, want %#x", implementer(), want)
		}
	}
	want384, want521 := "go words", "go neon"
	if cpu.ARM64.HasSVE || cpu.ARM64.HasCPUID && implementer() != 'a' {
		want384 += " neon"
	}
	if cpu.ARM64.HasSVE && cpu.ARM64.HasSVE2 {
		want384, want521 = want384+" sve2", want521+" sve2"
	}
	for want, configs := range map[string][]config{want384: configs384, want521: configs521} {
		var got []string
		for _, c := range configs {
			if f, ok := c.newField(4).(*trios); ok && (f.w.sve != 0) != (c.name == "sve2") || c.units != (c.name != "go") {
				t.Error(c.name)
			}
			got = append(got, c.name)
		}
		if strings.Join(got, " ") != want {
			t.Error(got, ", want ", want)
		}
	}
	if trios384(0).newField(spareTrio - 4); !panics(func() { trios384(0).newField(spareTrio - 3) }) {
		t.Error("the limit of the planes")
	}
	if os.Getenv("FASTP_CHILD") != "" {
		return
	}
	for _, off := range []string{"sve", "sve2", "cpuid", "sve=off,cpu.cpuid"} {
		if out, err := child("TestTrioChoice", "cpu."+off+"=off"); err != nil && !errors.Is(err, syscall.ENOEXEC) {
			t.Errorf("without %s: %s", off, out)
		}
	}
}

// Places beyond the capacity, tables of other sizes and joins without columns are refused.
func TestTrioBounds(t *testing.T) {
	for _, use := range append(configs384[1:len(configs384):len(configs384)], configs521[1:]...) {
		f, digits := use.newField(64), make([]uint16, 4)
		table := f.table(nil, vec{0, 4}, vec{4, 4}, order(3), true)
		for i, call := range []func(){
			func() { f.set(64, words{}) },
			func() { f.get(64) },
			func() { f.pick(vec{61, 4}, vec{0, 4}, table, digits) },
			func() { f.pick(vec{0, 4}, vec{61, 4}, table, digits) },
			func() { f.scan(vec{61, 4}, vec{0, 4}, table, digits) },
			func() { f.scan(vec{0, 4}, vec{61, 4}, table, digits) },
			func() { f.scan(vec{0, 4}, vec{4, 4}, table, digits[:3]) },
			func() { f.scan(vec{0, 4}, vec{4, 4}, nil, digits) },
			func() { f.scan(vec{0, 4}, vec{4, 4}, table[:0], digits) },
			func() { f.scan(vec{0, 4}, vec{4, 4}, table[8:], digits) },
			func() { f.scan(vec{0, 4}, vec{4, 4}, make([]uint64, 65*len(table)), digits) },
			func() { f.(chains).join(vec{0, 4}, vec{10, 0}, vec{20, 0}, vec{40, 24}) },
		} {
			if !panics(call) {
				t.Error(use.name, ": call ", i, " is not refused")
			}
		}
		if f, ok := f.(*trios); ok && (!panics(func() { f.double(vec{49, 16}, 1) }) ||
			!panics(func() { f.join(vec{2, 4}, vec{10, 1}, vec{20, 1}, vec{41, 24}) })) {
			t.Error(use.name, ": a state beyond the capacity is not refused")
		}
		f.mov(vec{0, 4}, vec{60, 4}) // the last places are taken
		f.scan(vec{60, 4}, vec{0, 4}, table, digits)
		f.scan(vec{0, 4}, vec{60, 4}, table, digits)
		f.(chains).join(vec{2, 4}, vec{60, 4}, vec{60, 4}, vec{10, 24})
	}
}

// double and steps leave all planes as they are outside their state, also behind the capacity.
func TestTrioWrites(t *testing.T) {
	r := seeded(t)
	for i, format := range trioFormats {
		f := format.newField(64).(*trios)
		for e := range trioStride {
			f.extreme(e, 1, r)
		}
		want := f.w.planes
		f.twice(&f.w, 8, 2)
		f.steps(&f.w, 8, 40, 50, 2)
		for k := range want {
			if copy(want[k][8:32], f.w.planes[k][8:]); want[k] != f.w.planes[k] {
				t.Error("format ", i, ", plane ", k)
			}
		}
	}
}

// scan takes tables of up to 256 entries.
func TestLargestTable(t *testing.T) {
	for _, use := range append(configs384[1:len(configs384):len(configs384)], configs521[1:]...) {
		f, places := use.newField(520), make([]uint16, 256)
		for i := range places {
			places[i] = uint16(i)
			f.set(8+i, words{uint64(i)})
			f.set(264+i, words{uint64(i), 1})
		}
		f.scan(vec{0, 4}, vec{4, 4}, f.table(nil, vec{8, 256}, vec{264, 256}, places, true), []uint16{2, 4, 256, 510})
		for i, at := range []uint64{1, 2, 128, 255} {
			if f.get(i) != (words{at}) || f.get(4+i) != (words{at, 1}) {
				t.Error(use.name, ": entry ", at)
			}
		}
	}
}

// On P-521, double and steps carry a difference before they square it. Here its limbs lie where the carry turns, and in
// steps the last one carries.
func TestTrioCarries(t *testing.T) {
	r, p := seeded(t), implementations[1].p
	for i := 1; i < len(trioFormats); i += 2 {
		f, carried := trioFormats[i].newField(32).(*trios), [2]int{}
		edge := func(e int) *big.Int {
			x := new(big.Int)
			for k := 8; k >= 0; k-- {
				limb := (1<<(57-k/8) + r.Int64N(3) - 1) * (1 - 2*r.Int64N(2))
				f.w.planes[k][e] = uint64(limb)
				x.Lsh(x, 58).Add(x, big.NewInt(limb))
			}
			return x
		}
		square := func(x *big.Int) words { return wordsOf(x.Mul(x, x).Mod(x, p)) }
		for range 10000 {
			for e := range 32 {
				f.set(e, words{})
			}
			H := edge(7) // with s = t = 0, ee = H²
			if f.double(vec{0, 16}, 1); f.get(11) != square(H) {
				t.Fatal("double, format ", i)
			}
			// With y = Y = 0, hh = z = 1 and b + 2X = −1/4, E is 1. So the step leaves X = b, b = v and hh = (v − b)².
			b, v := edge(13), edge(24)
			X := new(big.Int).Lsh(b, 2)
			X.Add(X, big.NewInt(1)).Mul(X, new(big.Int).ModInverse(big.NewInt(-8), p))
			for e, w := range map[int]words{12: wordsOf(X.Mod(X, p)), 15: {}, 16: {1}, 17: {1}} {
				f.set(e, w)
			}
			if f.steps(&f.w, 0, 25, 26, 1); f.get(17) != square(v.Sub(v, b)) || !f.inRange(17) {
				t.Fatal("steps, format ", i)
			}
			if c := (int64(f.w.planes[8][13]-f.w.planes[8][12]) + 1<<57) >> 58; c != 0 {
				carried[(c+1)/2]++
			}
		}
		if carried[1] == 0 || carried[0] == 0 && f.sve != 0 { // these inputs make none below zero on NEON
			t.Error("format ", i, ": carries out of the last limb ", carried)
		}
	}
}
