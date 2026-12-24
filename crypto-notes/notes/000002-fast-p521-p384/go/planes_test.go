package fastp

import (
	"crypto/elliptic"
	"math/big"
	"math/rand/v2"
	"runtime"
	"strings"
	"testing"
)

// bound is the number that limb k stays below, so that the element can be negated in a table. most is the greatest fresh
// limb.
func (f *format) bound(k int) uint64 { return f.bias[k] + 1 }

func (f *format) most(k int) uint64 {
	if len(f.at) == 8 {
		return 9 << 45
	}
	return f.mask[k] + 1 + 1<<13
}

func (f *planes) isFresh(i int) bool {
	for k := range f.at {
		if f.w[k][i] > f.most(k) {
			return false
		}
	}
	return true
}

func (f *planes) extreme(i int, r *rand.Rand) *big.Int {
	x := new(big.Int)
	for k, at := range f.at {
		f.w[k][i] = []uint64{0, 1, f.mask[k], f.bound(k) - 1, f.bound(k) - 1, r.Uint64N(f.bound(k))}[r.IntN(6)]
		x.Add(x, new(big.Int).Lsh(new(big.Int).SetUint64(f.w[k][i]), uint(at)))
	}
	return x
}

func (f *planes) inRange(i int) bool {
	for k := range f.at {
		if f.w[k][i] >= f.bound(k) {
			return false
		}
	}
	return true
}

func addPlanes(name string, newField func(int) field) {
	implementations = append(implementations, implementation{name, newField(0).(*planes).p.m.big(), newField,
		func(g field, i int, r *rand.Rand) *big.Int { return g.(*planes).extreme(i, r) },
		func(g field, i int) bool { return g.(*planes).inRange(i) }})
}

// loose sets element i to limbs at the edges of what products and sums take.
func (f *planes) loose(i int, r *rand.Rand) *big.Int {
	x := new(big.Int)
	for k, at := range f.at {
		f.w[k][i] = []uint64{0, map[int]uint64{8: 3<<48 - 1, 11: f.bias[k]}[len(f.at)]}[r.IntN(2)]
		x.Add(x, new(big.Int).Lsh(new(big.Int).SetUint64(f.w[k][i]), uint(at)))
	}
	return x
}

// fresh sets element i to limbs at the edges of what a product or a sum leaves.
func (f *planes) fresh(i int, r *rand.Rand) *big.Int {
	x := new(big.Int)
	for k, at := range f.at {
		f.w[k][i] = []uint64{0, 1, f.mask[k], f.most(k), f.most(k), r.Uint64N(f.mask[k])}[r.IntN(6)]
		x.Add(x, new(big.Int).Lsh(new(big.Int).SetUint64(f.w[k][i]), uint(at)))
	}
	return x
}

// double and join agree with the forms of comb.go on limbs at their bounds.
func TestChains(t *testing.T) {
	for _, im := range implementations {
		if _, ok := im.newField(0).(*planes); ok {
			runChains(t, im, 1000)
		}
	}
}

func runChains(t *testing.T, im implementation, turns int) {
	f, o, r := im.newField(100).(*planes), bigField{im.p, make([]big.Int, 100)}, seeded(t)
	for range turns {
		for i := 2; i < 40; i++ {
			if o.w[i].Mod(f.extreme(i, r), im.p); 12 <= i && i < 16 || 24 <= i && i < 32 {
				o.w[i].Mod(f.fresh(i, r), im.p)
			}
		}
		n := 1 + r.IntN(5)
		for _, g := range []frame{{f, 40}, {o, 40}} {
			g.double(vec{8, 16}, n)
			g.join(vec{2, 4}, vec{25, n}, vec{32, n})
		}
		for i := 2; i < 40; i++ {
			if scratch := 8 <= i && i < 12 || 16 <= i && i <= 24 || i == 32+n; !scratch && f.get(i) != o.get(i) {
				t.Fatal(im.name, ": element ", i)
			}
		}
	}
}

// format384 has no units: a call that reaches one panics too, but not over bounds.
func TestPlanesLimits(t *testing.T) {
	for i, beyond := range []func(){
		func() { format384.newField(stride - lanes + 1) },
		func() { format384.newField(8).(*planes).run(vec{8, 1}, 1) },
		func() { format384.newField(15).(*planes).double(vec{0, 16}, 1) },
		func() { format384.newField(8).set(8, words{}) },
		func() { format384.newField(8).pick(vec{8, 1}, one, make([]uint64, 16), []uint16{0}) },
		func() { format384.newField(8).pick(one, vec{8, 1}, make([]uint64, 16), []uint16{0}) },
	} {
		func() {
			defer func() {
				if err, ok := recover().(runtime.Error); ok && !strings.Contains(err.Error(), "out of range") {
					t.Error("call ", i, ": ", err)
				}
			}()
			beyond()
			t.Error("no panic in call ", i)
		}()
	}
}

// These are refused before a unit is called, of which format384 has none.
func TestPlanesRefusals(t *testing.T) {
	f := format384.newField(600).(*planes)
	for i, call := range []func(){
		func() { f.double(vec{0, 16}, 0) },
		func() { f.join(vec{2, 4}, vec{8, 0}, vec{9, 0}, vec{16, 24}) },
		func() { f.scan(vec{0, 256}, vec{256, 256}, make([]uint64, 128), make([]uint16, 256)) },
		func() { f.scan(one, one, nil, []uint16{0}) },
		func() { f.scan(one, one, make([]uint64, 64), []uint16{0}) },
		func() {
			newModulus(new(big.Int).Lsh(big.NewInt(1), 532).SetBit(new(big.Int).Lsh(big.NewInt(1), 532), 0, 1), big.NewInt(1)).useLanes()
		},
	} {
		func() {
			defer func() {
				if text, _ := recover().(string); !strings.HasPrefix(text, "fastp: internal error") {
					t.Error("call ", i)
				}
			}()
			call()
		}()
	}
}

func TestPlanesConstants(t *testing.T) {
	for times, f := range map[int64]*format{3: format384, 2: format521} {
		p, bias, fold := f.p.m.big(), new(big.Int), new(big.Int)
		for k, at := range f.at {
			bias.Add(bias, new(big.Int).Lsh(new(big.Int).SetUint64(f.bias[k]), uint(at)))
			fold.Add(fold, new(big.Int).Lsh(new(big.Int).SetUint64(f.fold[k]), uint(at)))
		}
		if bias.Cmp(new(big.Int).Mul(p, big.NewInt(times))) != 0 || fold.Add(fold, p).Cmp(new(big.Int).Lsh(big.NewInt(1), uint(p.BitLen()))) != 0 {
			t.Error("a constant is wrong")
		}
	}
	if format384.p.m != wordsOf(elliptic.P384().Params().P) || format521.p.m != wordsOf(elliptic.P521().Params().P) {
		t.Error("a modulus is wrong")
	}
}
