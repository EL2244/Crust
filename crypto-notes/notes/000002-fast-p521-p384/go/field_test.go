package fastp

import (
	"crypto/elliptic"
	"math/big"
	"math/bits"
	"math/rand/v2"
	"reflect"
	"runtime"
	"sync"
	"testing"
	"unsafe"
)

// An implementation is a field under test. Files for other implementations append theirs in init.
type implementation struct {
	name     string
	p        *big.Int
	newField func(capacity int) field
	// extreme, if there is one, sets element i to limbs at the edges of the range that the methods accept, chosen by r,
	// and returns its value. inRange reports whether element i lies in that range.
	extreme func(f field, i int, r *rand.Rand) *big.Int
	inRange func(f field, i int) bool
}

var implementations = []implementation{
	{name: "P-384", p: elliptic.P384().Params().P, newField: newField384},
	{name: "P-521", p: elliptic.P521().Params().P, newField: newField521},
}

// edgy returns a residue whose 16-bit pieces are often all zeros or all ones, or a number next to 0 or p.
func edgy(r *rand.Rand, p *big.Int) *big.Int {
	x := new(big.Int)
	switch kind := r.IntN(8); kind {
	case 0:
		return x.SetInt64(r.Int64N(3))
	case 1:
		return x.Sub(p, big.NewInt(1+r.Int64N(3)))
	default:
		var piece uint64
		for range (p.BitLen() + 15) / 16 {
			if r.IntN(kind*kind-3) == 0 { // runs get longer with kind
				piece = [3]uint64{0, 0xffff, r.Uint64() & 0xffff}[r.IntN(3)]
			}
			x.Lsh(x, 16).Or(x, big.NewInt(int64(piece)))
		}
		return x.Rsh(x, uint(-p.BitLen()&15)).Mod(x, p)
	}
}

// runField runs a random program on a field and on the oracle, and compares all elements after each step, so that
// writes outside the result show too.
func runField(t testing.TB, im implementation, r *rand.Rand, steps int) {
	const size = 100
	f, o := im.newField(size), bigField{im.p, make([]big.Int, size)}
	var weight [size]int
	fill := func(i int) {
		weight[i] = 1
		if im.extreme != nil && r.IntN(2) == 0 {
			o.w[i].Mod(im.extreme(f, i, r), im.p)
			return
		}
		o.w[i].Set(edgy(r, im.p))
		w := wordsOf(&o.w[i])
		f.set(i, w)
	}
	for i := range size {
		fill(i)
	}
	for step := range steps {
		// Three places that do not overlap; an operand may be the result, or the other operand.
		n, turn := r.IntN(34), r.Perm(3)
		at := func(k int) vec { return vec{33*turn[k] + r.IntN(34-n), n} }
		d, a, b := at(0), at(1), at(2)
		switch r.IntN(6) {
		case 0:
			a = d
		case 1:
			b = d
		case 2:
			b = a
		}
		for range r.IntN(n + 1) {
			fill(r.IntN(size))
		}
		last, third := vec{size - 1, min(n, 1)}, b.slice(0, n/3)
		if n%3 != 0 || b == d {
			third = last
		}
		// A table of up to 32 entries is read into up to 16 places.
		entries, digits := 1<<r.IntN(6), make([]uint16, 1+r.IntN(16), 24)
		if im.name == "P-384/words" {
			digits = digits[:(len(digits)+3)&^3]
		} else if runtime.GOARCH == "arm64" {
			digits = digits[:max(len(digits), 4)]
		}
		x, y, tx, ty := vec{0, entries}, vec{32, entries}, vec{64 + r.IntN(2), len(digits)}, vec{82 + r.IntN(2), len(digits)}
		places := order(bits.Len(uint(entries)))
		for i := range digits {
			digits[i] = uint16(r.IntN(2 * entries))
		}
		product, sum := func(int) int { return 1 }, func(i int) int { return weight[a.at+i] + weight[b.at+i] }
		op := []struct {
			name   string
			run    func(g field)
			weight func(i int) int // of d[i]
		}{
			{"mul", func(g field) { g.mul(d, a, b) }, product},
			{"mul, periodic", func(g field) { g.mul(d, a, third) }, product},
			{"sqr", func(g field) { g.sqr(d, a) }, product},
			{"add", func(g field) { g.add(d, a, b) }, sum},
			{"sub", func(g field) { g.sub(d, a, b) }, product},
			{"mov", func(g field) { g.mov(d, a) }, func(i int) int { return weight[a.at+i] }},
			{"mov, of one", func(g field) { g.mov(d, last) }, func(int) int { return weight[last.at] }},
			{"pick", func(g field) { g.pick(tx, ty, g.table(nil, x, y, places, false), digits) }, func(i int) int { return weight[d.at+i] }},
			{"scan", func(g field) { g.scan(tx, ty, g.table(nil, x, y, places, true), digits) }, func(i int) int { return weight[d.at+i] }},
		}[r.IntN(9)]
		for i := range n {
			if op.weight(i) > maxWeight {
				fill(a.at + i)
				fill(b.at + i)
			}
			weight[d.at+i] = op.weight(i)
		}
		op.run(f)
		op.run(o)
		for i := range size {
			if got, want := f.get(i), o.get(i); got != want || im.inRange != nil && !im.inRange(f, i) {
				t.Fatalf("%s: step %d, %s on %v %v %v: element %d is %x, want %x", im.name, step, op.name, d, a, b, i, got, want)
			}
		}
	}
	f.clear()
	for i := range size {
		if f.get(i) != (words{}) {
			t.Fatalf("%s: element %d is not cleared", im.name, i)
		}
	}
}

func TestFields(t *testing.T) {
	for _, im := range implementations {
		t.Run(im.name, func(t *testing.T) {
			t.Parallel()
			runField(t, im, seeded(t), 5000)
		})
	}
}

func TestChainsOf(t *testing.T) {
	for _, im := range implementations {
		f := im.newField(16)
		if _, ok := f.(chains); ok != (chainsOf(f) != nil) {
			t.Error(im.name)
		}
	}
}

// The second factor repeats with periods that some units do not take: not a multiple of three, of four or of eight.
func TestPeriods(t *testing.T) {
	r := seeded(t)
	for _, im := range implementations {
		for _, period := range []int{2, 6, 28, 36} {
			f, o := im.newField(200), bigField{im.p, make([]big.Int, 200)}
			for i := range 200 {
				o.w[i].Set(edgy(r, im.p))
				f.set(i, o.get(i))
			}
			for _, g := range []field{f, o} {
				g.mul(vec{0, 2 * period}, vec{72, 2 * period}, vec{144, period})
			}
			for i := range 200 {
				if f.get(i) != o.get(i) {
					t.Fatal(im.name, ", period ", period, ": element ", i)
				}
			}
		}
	}
}

func FuzzFields(f *testing.F) {
	f.Add(uint64(1))
	f.Fuzz(func(t *testing.T, seed uint64) {
		for _, im := range implementations {
			runField(t, im, rand.New(rand.NewPCG(seed, 0)), 20)
		}
	})
}

var held sync.Map

// address is for arguments of checkasm.Call. What p points to is kept in the heap: a stack can move, and the collector
// does not follow numbers.
func address[T any](p *T) uintptr {
	held.Store(p, nil)
	return uintptr(unsafe.Pointer(p))
}

// Fields in planes refuse more elements than these hold, and on arm64 double with n = 0 leaves the state alone.
func TestFieldLimits(t *testing.T) {
	for _, im := range implementations {
		f := im.newField(16)
		if kind := reflect.ValueOf(f).Kind(); kind == reflect.Pointer && im.name != "P-384/words" && !panics(func() { im.newField(stride - lanes + 1) }) {
			t.Error(im.name, ": no limit")
		}
		// The callers of the units check the room that they are given (for words, TestWordsBounds).
		if _, ok := f.(chains); ok && reflect.ValueOf(f).Kind() == reflect.Pointer && im.name != "P-384/words" {
			in := func(capacity int) chains { return im.newField(capacity).(chains) }
			in(16).double(vec{0, 16}, 1)
			in(40).join(vec{2, 4}, vec{8, 2}, vec{11, 2}, vec{16, 24})
			for i, beyond := range []func(){
				func() { in(11).double(vec{0, 16}, 1) },
				func() { in(35).join(vec{2, 4}, vec{8, 2}, vec{11, 2}, vec{16, 24}) },
				func() { in(41).join(vec{2, 4}, vec{40, 2}, vec{11, 2}, vec{16, 24}) },
				func() { in(41).join(vec{2, 4}, vec{11, 2}, vec{40, 2}, vec{16, 24}) },
				func() { f.mul(vec{15, 2}, vec{0, 2}, vec{2, 2}) },
				func() { f.mul(vec{0, 2}, vec{15, 2}, vec{2, 2}) },
				func() { f.mul(vec{0, 2}, vec{2, 2}, vec{15, 2}) },
				func() { f.sqr(vec{15, 2}, vec{0, 2}) },
				func() { f.sqr(vec{0, 2}, vec{15, 2}) },
				func() { f.add(vec{15, 2}, vec{0, 2}, vec{2, 2}) },
				func() { f.add(vec{0, 2}, vec{15, 2}, vec{2, 2}) },
				func() { f.add(vec{0, 2}, vec{2, 2}, vec{15, 2}) },
				func() { f.sub(vec{15, 2}, vec{0, 2}, vec{2, 2}) },
				func() { f.sub(vec{0, 2}, vec{15, 2}, vec{2, 2}) },
				func() { f.sub(vec{0, 2}, vec{2, 2}, vec{15, 2}) },
				func() { f.mov(vec{15, 2}, vec{0, 2}) },
				func() { f.mov(vec{0, 2}, vec{15, 2}) },
				func() { f.mov(vec{0, 2}, vec{16, 1}) },
				func() {
					f.scan(vec{13, 4}, vec{0, 4}, f.table(nil, vec{0, 8}, vec{8, 8}, order(4), true), make([]uint16, 4))
				},
			} {
				if !panics(beyond) {
					t.Error(im.name, ": no check in call ", i)
				}
			}
		}
		f.set(5, words{7})
		if own, ok := f.(chains); ok && runtime.GOARCH == "arm64" {
			if own.double(vec{0, 16}, 0); f.get(5) != (words{7}) {
				t.Error(im.name, ": doubled")
			}
		}
	}
}
