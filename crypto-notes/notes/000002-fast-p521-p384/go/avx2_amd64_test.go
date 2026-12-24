//go:build !purego

package fastp

import (
	"math/big"
	"math/rand/v2"
	"runtime"
	"testing"
	"unsafe"

	"fastp/internal/checkasm"
)

// bound is the size that limb k of an element stays within.
func (f *pairing) bound(k int) int64 {
	b := int64(1<<f.width + 1<<16)
	if f.halved && k == 2*f.planes-1 {
		b *= 2
	}
	return b
}

func (f *pairs) limbOf(i, k int) int64 {
	return int64(int32(f.w[k%f.planes][i] >> (k / f.planes * 32)))
}

func (f *pairs) setLimb(i, k int, limb int64) {
	shift := k / f.planes * 32
	f.w[k%f.planes][i] = f.w[k%f.planes][i]&^((1<<32-1)<<shift) | uint64(uint32(limb))<<shift
}

// extreme often gives all limbs one sign, where columns are largest.
func (f *pairs) extreme(i int, r *rand.Rand) *big.Int {
	x, all := new(big.Int), r.IntN(4)
	for k := 2*f.planes - 1; k >= 0; k-- {
		b := f.bound(k)
		limb := []int64{b, -b, 0, 1, -1, r.Int64N(2*b+1) - b}[[]int{0, 1, r.IntN(2), r.IntN(6)}[all]]
		f.setLimb(i, k, limb)
		x.Lsh(x, uint(f.width)).Add(x, big.NewInt(limb))
	}
	if f.halved {
		x.Lsh(x, 1)
	}
	return x
}

func (f *pairs) inRange(i int) bool {
	for k := range 2 * f.planes {
		if x := f.limbOf(i, k); max(x, -x) > f.bound(k) {
			return false
		}
	}
	return true
}

func pairings() (all []implementation) {
	for i, configs := range [][]config{configs384, configs521} {
		for _, use := range configs {
			if use.name == "avx2" {
				all = append(all, implementation{implementations[i].name + "/avx2", implementations[i].p, use.newField,
					func(g field, i int, r *rand.Rand) *big.Int { return g.(*pairs).extreme(i, r) },
					func(g field, i int) bool { return g.(*pairs).inRange(i) }})
			}
		}
	}
	return all
}

func init() { implementations = append(implementations, pairings()...) }

func paired(t *testing.T) []implementation {
	t.Helper()
	needs(t, "avx2")
	return pairings()
}

// Products are right up to the ranges of factors that fits384 and fits521 in _asm allow, in halves of the bound on limbs,
// and keep to the range on which the generator's check of the rounds rests.
func TestPairsProducts(t *testing.T) {
	for _, im := range paired(t) {
		f, r := im.newField(8).(*pairs), seeded(t)
		ranges := [][4]int64{{-2, 2, -2, 2}, {-4, 4, -4, 4}, {-2, 2, -8, 8}, {-1, 1, -17, 17}, {-17, 17, -1, 1}}
		if f.halved {
			ranges = [][4]int64{{-2, 2, -2, 2}, {-12, 12, -5, 7}, {-9, 9, 0, 10}, {-12, 12, -7, 5}, {-12, 12, -6, 6}}
		}
		for i := range f.w[scratchPlane] { // nothing is read there that the product has not written
			f.w[scratchPlane][i] = r.Uint64()
		}
		// put gives the limbs below a cut one end of the range and those above it the other, or draws the ends.
		put := func(i int, ends []int64) *big.Int {
			x, cut, how := new(big.Int), r.IntN(2*f.planes+1), r.IntN(3)
			for k := 2*f.planes - 1; k >= 0; k-- {
				half, end := f.bound(k)/2, []int{0, 1, r.IntN(2)}[how]
				if !f.halved {
					half += 1 << 15
				}
				if k < cut {
					end = 1 - end
				}
				f.setLimb(i, k, ends[end]*half)
				x.Lsh(x, uint(f.width)).Add(x, big.NewInt(ends[end]*half))
			}
			if f.halved {
				x.Lsh(x, 1)
			}
			return x
		}
		for turn := range 40000 {
			g := ranges[turn%len(ranges)]
			want := new(big.Int).Mul(put(2, g[:2]), put(3, g[2:]))
			if f.mul(vec{4, 1}, vec{2, 1}, vec{3, 1}); f.get(4) != wordsOf(want.Mod(want, im.p)) {
				t.Fatal(im.name, ": a wrong product of factors in ", g)
			}
			for k := range 2 * f.planes {
				if x, b := f.limbOf(4, k), f.bound(k); f.halved && (x < 0 || x > b) || !f.halved && 2*max(x, -x) > b+1<<16 {
					t.Fatalf("%s: limb %d of a product is %d, for a bound of %d on elements", im.name, k, x, b)
				}
			}
		}
	}
}

// The callers refuse what the units cannot take.
func TestPairsLimits(t *testing.T) {
	for _, im := range paired(t) {
		f := im.newField(40).(*pairs)
		digits, group := make([]uint16, 1, 8), 8*f.planes
		for i, call := range []func(){
			func() { f.double(vec{8, 16}, 0) },
			func() { f.join(vec{2, 4}, vec{7, 0}, vec{8, 0}, vec{8, 24}) },
			func() { f.join(vec{2, 4}, vec{7, 1}, vec{39, 1}, vec{8, 24}) },
			func() { f.set(40, words{}) },
			func() { f.pick(vec{40, 1}, vec{2, 1}, make([]uint64, group), digits) },
			func() { f.pick(vec{2, 1}, vec{40, 1}, make([]uint64, group), digits) },
			func() { f.mul(vec{2, 2}, vec{2, 2}, vec{40, 1}) },
			func() { f.mov(vec{2, 2}, vec{40, 1}) },
			func() { f.double(vec{29, 16}, 1) },
			func() { f.join(vec{2, 4}, vec{7, 1}, vec{8, 1}, vec{17, 24}) },
			func() { f.scan(vec{2, 1}, vec{3, 1}, make([]uint64, 0, group), digits) },
			func() { f.scan(vec{2, 1}, vec{3, 1}, make([]uint64, group+1), digits) },
			func() { f.scan(vec{2, 1}, vec{3, 1}, make([]uint64, 17*group), digits) },
			func() { f.scan(vec{2, 1}, vec{3, 1}, make([]uint64, group), digits[:1:7]) },
			func() { im.newField(stride - lanes + 1) },
		} {
			if !panics(call) {
				t.Error(im.name, ": call ", i, " of the list does not panic")
			}
		}
		// The largest table
		r, o := seeded(t), bigField{im.p, make([]big.Int, 140)}
		f = im.newField(140).(*pairs)
		for i := range 128 {
			o.w[i].Mod(f.extreme(i, r), im.p)
		}
		for d := range uint16(128) {
			digits[0] = d | mark
			for _, g := range []field{f, o} {
				g.scan(vec{130, 1}, vec{131, 1}, g.table(nil, vec{0, 64}, vec{64, 64}, order(7), true), digits)
			}
			if f.get(130) != o.get(130) || f.get(131) != o.get(131) {
				t.Fatal(im.name, ": a wrong entry for digit ", d)
			}
		}
	}
}

// double and join agree with the forms of comb.go on limbs at their bounds, whatever the registers hold. The units keep
// BP, R14 and R15, and clear the upper halves.
func TestPairsChains(t *testing.T) {
	for _, im := range paired(t) {
		f, o, r := im.newField(100).(*pairs), bigField{im.p, make([]big.Int, 100)}, seeded(t)
		checked, w, entries := *f.pairing, address(&f.w), map[string]uintptr{}
		unit := func(name string, args ...uintptr) {
			if entries[name] == 0 {
				entries[name] = checkasm.Entry("fastp." + name + "Pairs" + im.name[2:5])
			}
			entry, before := entries[name], checkasm.Filled(r.Uint64)
			s := checkasm.Call(entry, before, args...)
			for _, v := range s.Vector[:16] {
				if [6]uint64(v[2:]) != [6]uint64{} {
					t.Fatal(name, " leaves upper halves")
				}
			}
			if s.General[bp] != uint64(entry) || [2]uint64(s.General[r14:]) != [2]uint64(before.General[r14:]) {
				t.Fatal(name, " changes BP, R14 or R15")
			}
		}
		type u = uintptr
		checked.mul = func(_ *space, d, a, b, n int, step uint64) { unit("mul", w, u(d), u(a), u(b), u(n), u(step)) }
		checked.sum = func(_ *space, d, a, b, n int, sign uint64) { unit("sum", w, u(d), u(a), u(b), u(n), u(sign)) }
		checked.move = func(_ *space, d, a, n int, step uint64) { unit("move", w, u(d), u(a), u(n), u(step)) }
		checked.double = func(_ *space, d, n int) { unit("double", w, u(d), u(n)) }
		checked.step = func(_ *space, d, x, y, n int) { unit("step", w, u(d), u(x), u(y), u(n)) }
		checked.scan = func(_ *space, d, n int, t []uint64, digits []uint16, negate uint64) {
			unit("scan", w, u(d), u(n), u(unsafe.Pointer(&t[0])), u(len(t)), 0, u(unsafe.Pointer(&digits[0])), u(len(digits)), 0, u(negate))
		}
		for turn := range 2000 {
			if turn == 1000 && vectorLevel == 2 {
				f.pairing = &checked
			}
			for i := 2; i < 42; i++ {
				o.w[i].Mod(f.extreme(i, r), im.p)
			}
			digits := []uint16{uint16(r.IntN(8)), mark | uint16(r.IntN(8)), 9: 0}
			for _, g := range []frame{{f, 42}, {o, 42}} {
				g.mul(vec{12, 4}, vec{12, 4}, vec{16, 4})
				g.double(vec{8, 16}, 1+turn%3)
				g.join(vec{2, 4}, vec{25, 1 + turn%4}, vec{29, 1 + turn%4})
				g.scan(vec{6, 1}, vec{7, 1}, g.table(nil, vec{34, 4}, vec{38, 4}, order(3), true), digits[turn%2:][:1])
			}
			if f.get(24) != (words{}) {
				t.Fatal(im.name, ": join looks ahead to an element that it has not set")
			}
			for _, i := range []int{2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 25, 26, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40, 41, 72, 73} {
				if f.get(i) != o.get(i) || !f.inRange(i) {
					t.Fatal(im.name, ": element ", i)
				}
			}
		}
	}
	if vectorLevel < 2 {
		lacks(t, "ifma", "the registers are not checked: checkasm needs AVX-512")
	}
}

// sum takes a sum of two products as its first operand, as join needs it.
func TestPairsWideSums(t *testing.T) {
	for _, im := range paired(t) {
		f, r := im.newField(8).(*pairs), seeded(t)
		for range 2000 {
			a, b := new(big.Int), f.extreme(3, r)
			for k := 2*f.planes - 1; k >= 0; k-- {
				limb := []int64{-f.bound(k) - 1<<16, f.bound(k) + 1<<16}[r.IntN(2)]
				if f.halved {
					limb = 2 * f.bound(k) * r.Int64N(2)
				}
				f.setLimb(2, k, limb)
				a.Lsh(a, uint(f.width)).Add(a, big.NewInt(limb))
			}
			if f.halved {
				a.Lsh(a, 1)
			}
			f.add(vec{4, 1}, vec{2, 1}, vec{3, 1})
			f.sub(vec{5, 1}, vec{2, 1}, vec{3, 1})
			sum, difference := new(big.Int).Add(a, b), new(big.Int).Sub(a, b)
			if f.get(4) != wordsOf(sum.Mod(sum, im.p)) || f.get(5) != wordsOf(difference.Mod(difference, im.p)) || !f.inRange(4) || !f.inRange(5) {
				t.Fatal(im.name, ": a wrong sum")
			}
		}
	}
}

// clear leaves nothing, also in the scratch.
func TestPairsClear(t *testing.T) {
	for _, im := range paired(t) {
		f, r := im.newField(60).(*pairs), seeded(t)
		for i := range 60 {
			f.extreme(i, r)
		}
		f.mul(vec{12, 4}, vec{12, 4}, vec{16, 4})
		f.double(vec{8, 16}, 1)
		f.join(vec{2, 4}, vec{25, 3}, vec{30, 3}, vec{36, 24})
		if f.clear(); f.w != (space{}) {
			t.Error(im.name, ": words are left")
		}
	}
}

// The products set the six flags of MXCSR, and keep its modes.
func TestPairsFlags(t *testing.T) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	for _, im := range paired(t) {
		f := im.newField(60).(*pairs)
		for i, unit := range []func(){func() { f.mul(one, one, one) }, func() { f.double(vec{8, 16}, 1) }, func() { f.step(&f.w, 8, 40, 50, 1) },
			func() { divide30(new(division30), 1, 0) }, func() { update30(new(division30), 0) }} {
			for _, before := range []uint32{0x1f80, 0x1fa1, 0x1fbf, 0x7f80} {
				old := checkasm.SwapMXCSR(before)
				unit()
				if after := checkasm.SwapMXCSR(old); after != before|0x3f {
					t.Errorf("%s, unit %d: %#x after %#x", im.name, i, after, before)
				}
			}
		}
	}
}
