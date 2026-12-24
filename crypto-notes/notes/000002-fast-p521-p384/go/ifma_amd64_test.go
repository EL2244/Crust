//go:build !purego

package fastp

import (
	"crypto"
	"crypto/ecdh"
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"math/big"
	"os"
	"runtime"
	"slices"
	"strings"
	"testing"
	"unsafe"

	"fastp/internal/checkasm"

	"golang.org/x/sys/cpu"
)

func init() {
	if len(configs521) > 2 {
		for name, model := range map[string]uint32{"ifma": 0, "ifma, paced": 0x806f8, "ifma, wide": 0xb00f21, "ifma, drained": 0xa10f11} {
			f384, f521, _, _ := ifmaFormats(0, model)
			addPlanes("P-384/"+name, f384.newField)
			addPlanes("P-521/"+name, f521.newField)
		}
		f384, _, public, _ := ifmaFormats(0, 0xa06d1)
		f384.pace.mul = always
		addPlanes("P-384/ifma, wide and paced", f384.newField)
		addPlanes("P-521/ifma, wide and paced", public.newField)
	}
}

func TestModels(t *testing.T) {
	const masked = 0x806f0 // a Zen under the model of Sapphire Rapids
	free, spaced := pace{never, never, never}, pace{never, 3, never}
	zen4 := pace{never | drained, never | drained, never | drained}
	for model, want := range map[uint32]struct {
		p384, p521     pace
		public, secret uint64
		wide           bool
	}{
		0x606a6:  {free, spaced, 0, 0, false},              // Ice Lake
		0x806f8:  {pace{never, 1, 1}, pace{}, 0, 0, false}, // Sapphire Rapids
		0xc06f2:  {free, spaced, 0, 0, false},              // Emerald Rapids
		0xa06d1:  {free, spaced, 0, never, true},           // Granite Rapids
		0x400f10: {free, spaced, 0, 0, false},              // Diamond Rapids
		0xa00f11: {free, zen4, never, zen4.mul, true},      // the first of the family of Zen 4
		0xa10f11: {free, zen4, never, zen4.mul, true},      // Zen 4
		0xb00f21: {free, free, never, never, true},         // Zen 5
		masked:   {free, zen4, never, zen4.mul, true},
	} {
		var vendor uint32
		if model == masked {
			vendor = authenticAMD
		}
		f384, f521, public, secret := ifmaFormats(vendor, model)
		if f384.pace != want.p384 || f521.pace != want.p521 || public.pace != (pace{want.public, want.p521.double &^ drained, want.p521.steps &^ drained}) ||
			secret.pace != (pace{want.secret, want.p521.double, want.p521.steps}) {
			t.Errorf("model %#x: paces %x, %x, %x, %x", model, f384.pace, f521.pace, public.pace, secret.pace)
		}
		for _, f := range []format{f384, f521, public, secret} {
			if (f.wide != nil) != want.wide {
				t.Errorf("model %#x: 512 bits", model)
			}
		}
	}
	if Implementation() == "ifma" { // each shape gets its format
		_, f521, public, secret := ifmaFormats(cpuModel())
		if placeSums != (f521.pace.steps >= drained) {
			t.Error("placeSums is ", placeSums)
		}
		for s, want := range map[*shape]pace{p521().public: public.pace, p521().secret: secret.pace, p521().publicOnce: f521.pace, p521().secretOnce: f521.pace} {
			if got := s.work.New().(*work).field.(*planes).pace; got != want {
				t.Error(s.secret, s.once, got)
			}
		}
	}
	if standard {
		return
	}
	var made string
	name := func(s string) func(int) field { return func(n int) field { made += s; return newField521(n) } }
	c := newCurve(elliptic.P521(), ecdh.P521(), crypto.SHA512, []config{{name: "go", newField: name("f"), public: name("p"), secret: name("s")}})
	for _, s := range []*shape{c.public, c.secret, c.publicOnce, c.secretOnce} {
		s.work.New()
	}
	if made != "psff" {
		t.Error("fields for shapes: ", made)
	}
	if info, err := os.ReadFile("/proc/cpuinfo"); err == nil {
		v, m := cpuModel()
		if want := "vendor_id\t: " + string(binary.LittleEndian.AppendUint32(nil, v)); !strings.Contains(string(info), want) {
			t.Error("not ", want)
		}
		if want := fmt.Sprintf("model\t\t: %d\n", m>>4&15|m>>12&0xf0); !strings.Contains(string(info), want) {
			t.Error("not ", want)
		}
	}
}

// The units of P-521 that multiply end in stores of zero if their pace says so.
func TestDrainedUnits(t *testing.T) {
	needs(t, "ifma")
	w := new(space)
	for i, unit := range []func(pace uint64){
		func(pace uint64) { mul521(w, 0, 8, 16, 4, 4, pace) },
		func(pace uint64) { wide521(w, 0, 8, 16, 8, 8, pace) },
		func(pace uint64) { double521(w, 0, 1, pace) },
		func(pace uint64) { steps521(w, 0, 32, 40, 1, pace) },
	} {
		for _, pace := range []uint64{never, never | drained} {
			for k := range w {
				for j := range 64 {
					w[k][j] = 1<<46 + uint64(j)
				}
			}
			if unit(pace); (w[11][0] == 0) != (pace >= drained) {
				t.Errorf("unit %d, pace %x", i, pace)
			}
		}
	}
}

// clear reaches all that units can store to, also the spills that only the units of 512 bits use.
func TestPlanesCleared(t *testing.T) {
	for _, im := range implementations {
		for _, n := range []int{100, 101} {
			f, ok := im.newField(n).(*planes)
			if !ok {
				continue
			}
			for k := range f.w {
				for i := range f.w[k] {
					f.w[k][i] = 1
				}
			}
			f.clear()
			left := slices.Clone(f.w[11][:spills])
			for k := range f.at {
				left = append(left, f.w[k][:n]...)
			}
			if slices.Max(left) != 0 {
				t.Error(len(f.at), " limbs, capacity ", n)
			}
		}
	}
}

// Products, sums and the chains leave fresh limbs, and P-384 keeps to its planes.
func TestFresh(t *testing.T) {
	for _, im := range implementations {
		f, ok := im.newField(100).(*planes)
		if !ok {
			continue
		}
		o, r := bigField{im.p, make([]big.Int, 100)}, seeded(t)
		for k := len(f.at); k < 11; k++ {
			for i := range f.w[k] {
				f.w[k][i] = ^uint64(i)
			}
		}
		for range 3000 {
			for i := 40; i < 76; i++ {
				o.w[i].Mod(f.loose(i, r), im.p)
			}
			for _, g := range []frame{{f, 76}, {o, 76}} {
				g.mul(vec{6, 4}, vec{40, 4}, vec{60, 4})
				g.double(vec{2, 16}, 2)
				g.mul(vec{10, 12}, vec{40, 12}, vec{60, 4})
				g.add(vec{22, 5}, vec{40, 5}, vec{60, 5})
				g.sub(vec{27, 5}, vec{40, 5}, vec{60, 5})
				g.mov(vec{32, 4}, vec{50, 4})
				g.join(vec{32, 4}, vec{17, 3}, vec{70, 3})
			}
			for i := 6; i < 36; i++ {
				if !f.isFresh(i) || i != 16 && f.get(i) != o.get(i) { // join may write to the element before xs
					t.Fatal(im.name, ": element ", i)
				}
			}
		}
		for k := len(f.at); k < 11; k++ {
			for i, x := range f.w[k] {
				if x != ^uint64(i) {
					t.Fatal(im.name, ": plane ", k)
				}
			}
		}
	}
}

// Each round of steps384 has its own starts, which only large factors need. Here M and h are near their bounds (the
// names are those of _asm/loops.go).
func TestLargeFactors(t *testing.T) {
	needs(t, "ifma")
	f384, _, _, _ := ifmaFormats(0, 0)
	f, p, random := f384.newField(32).(*planes), p384().Params().P, seeded(t)
	mod := func(op func(z, x, y *big.Int) *big.Int) func(x, y *big.Int) *big.Int {
		return func(x, y *big.Int) *big.Int { z := op(new(big.Int), x, y); return z.Mod(z, p) }
	}
	add, sub, mul := mod((*big.Int).Add), mod((*big.Int).Sub), mod((*big.Int).Mul)
	limbs := func(i int, limb func() uint64) *big.Int {
		for k := range f.at {
			f.w[k][i] = limb()
		}
		w := f.get(i)
		return w.big()
	}
	large := func() uint64 { return mask48 - 1 - random.Uint64N(1<<40) }
	most := func() uint64 { return f.most(0) }
	for range 1000 {
		z, w, b, v, x, n := limbs(15, large), limbs(18, most), limbs(19, most), limbs(20, large), limbs(21, large), limbs(24, large)
		m := sub(p, limbs(25, large))
		f.set(25, wordsOf(m))
		f.set(16, words{1}) // e
		f.set(17, words{})  // X, so that h = H = b
		N := sub(w, m)
		r, M, I := sub(n, N), add(N, N), mul(add(b, b), add(b, b))
		d, E := mul(M, b), sub(mul(r, r), mul(I, b))
		j, EE := add(mul(r, E), mul(d, I)), mul(E, E)
		K := add(j, mul(r, E))
		z = mul(z, EE)
		f.steps(&f.w, 0, 21, 24, 1, never)
		for i, want := range []*big.Int{z, mul(EE, E), add(mul(x, z), mul(K, d)), mul(K, add(mul(j, M), EE)), mul(v, z)} {
			if f.get(15+i) != wordsOf(want) {
				t.Fatal("element ", 15+i)
			}
		}
	}
}

// A mask is made from the low byte of the count, so runs of 256 and more have to go by full blocks. With 512 bits too.
func TestLongRuns(t *testing.T) {
	needs(t, "ifma")
	f384, f521, _, _ := ifmaFormats(0, 0)
	wide384, wide521, _, _ := ifmaFormats(0, 0xb00f21)
	for _, g := range []format{f384, f521, wide384, wide521} {
		const n = 260
		f, r := g.newField(3*n).(*planes), seeded(t)
		o := bigField{f.p.m.big(), make([]big.Int, 3*n)}
		d, a, b := vec{0, n}, vec{n, n}, vec{2 * n, n}
		for _, op := range []func(field){func(h field) { h.mul(d, a, b) }, func(h field) { h.add(d, a, b) }, func(h field) { h.mov(d, a) }} {
			for i := range o.w {
				o.w[i].Mod(f.fresh(i, r), o.p)
			}
			op(f)
			op(o)
			for i := range n {
				if f.get(i) != o.get(i) {
					t.Fatal("element ", i)
				}
			}
		}
	}
}

// The units take all from their arguments, whatever the registers hold.
func TestRegistersOnEntry(t *testing.T) {
	for _, im := range implementations {
		if _, ok := im.newField(0).(*planes); ok {
			r, newField := seeded(t), im.newField
			im.newField = func(n int) field {
				f := newField(n).(*planes)
				throughCheckasm(t, f, func() uint64 { return []uint64{0, 1<<64 - 1, r.Uint64()}[r.IntN(3)] })
				return f
			}
			runField(t, im, r, 500)
			runChains(t, im, 100)
		}
	}
}

func BenchmarkUnits(b *testing.B) {
	if len(configs521) < 3 {
		b.Skip("no AVX-512 IFMA")
	}
	for _, use := range []config{configs384[len(configs384)-1], configs521[len(configs521)-1]} {
		f := use.newField(400).(*planes)
		t, digits := f.table(nil, vec{0, 32}, vec{32, 32}, order(6), true), make([]uint16, 88)
		for _, unit := range []struct {
			name string
			run  func()
		}{
			{"mul4", func() { f.mul(vec{8, 4}, vec{8, 4}, vec{16, 4}) }},
			{"mul64", func() { f.mul(vec{8, 64}, vec{8, 64}, vec{80, 64}) }},
			{"add4", func() { f.add(vec{8, 4}, vec{8, 4}, vec{16, 4}) }},
			{"add64", func() { f.add(vec{8, 64}, vec{8, 64}, vec{80, 64}) }},
			{"mov1", func() { f.mov(vec{8, 1}, vec{9, 1}) }},
			{"double87", func() { f.double(vec{8, 16}, 87) }},
			{"join87", func() { f.join(vec{2, 4}, vec{40, 87}, vec{140, 87}, vec{8, 24}) }},
			{"scan88", func() { f.scan(vec{40, 88}, vec{140, 88}, t, digits) }},
		} {
			b.Run(fmt.Sprint(len(f.at), "/", unit.name), func(b *testing.B) {
				for b.Loop() {
					unit.run()
				}
			})
		}
	}
}

func TestChoice(t *testing.T) {
	x := cpu.X86
	x.HasAVX = x.HasAVX && runtime.GOOS != "netbsd"
	_, avx2 := configNamed("avx2")
	if avx2 != (x.HasAVX && x.HasAVX2 && x.HasBMI1 && x.HasBMI2) {
		t.Error("the choice of AVX2 does not follow the features")
	}
	if ifma := x.HasAVX && x.HasAVX2 && x.HasBMI1 && x.HasBMI2 && x.HasAVX512F && x.HasAVX512BW && x.HasAVX512DQ && x.HasAVX512VL && x.HasAVX512IFMA && x.HasAVX512VBMI2; len(configs384) != len(configs521) ||
		!standard && ifma != (Implementation() == "ifma") {
		t.Error(Implementation())
	}
}

// The products set the six flags, and keep the modes.
func TestMXCSR(t *testing.T) {
	if len(configs521) < 3 {
		t.Skip("no AVX-512 IFMA")
	}
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	f384, f521, _, _ := ifmaFormats(0, 0xb00f21)
	for _, f := range []*planes{f384.newField(40).(*planes), f521.newField(40).(*planes)} {
		for i, call := range []func(){
			func() { f.mul(one, one, one) },
			func() { f.mul(vec{8, 8}, vec{8, 8}, one) },
			func() { f.units.double(&f.w, 0, 1, 0) },
			func() { f.steps(&f.w, 8, 1, 1, 1, 0) },
			func() { divide(new(division), 1, 0) },
			func() { update(new(division), 0) },
		} {
			for _, before := range []uint32{0x1f80, 0x1fa1, 0x1fbf, 0x7f80} {
				old := checkasm.SwapMXCSR(before)
				call()
				if after := checkasm.SwapMXCSR(old); after != before|0x3f {
					t.Errorf("call %d: %#x after %#x", i, after, before)
				}
			}
		}
	}
}

// Modulo a page, the fields lie behind all that calls on secrets store: plane k begins at word 8k.
func TestGap(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	for _, at := range []uintptr{unsafe.Offsetof(planes{}.capacity), unsafe.Offsetof(pairs{}.capacity)} {
		if at%4096 != 8*496 {
			t.Error("offset ", at, ", not 3,968 modulo 4,096")
		}
	}
	if size := unsafe.Sizeof(planes{}); size%4096 <= 8*496 {
		t.Error("the members of planes reach into the next page")
	}
	for _, c := range subjects() {
		_, private, _ := c.keys()
		q, u := private.PublicKeyBytes(), c.half
		peer := c.newComb(c.secret, q, &u)
		for name, call := range map[string]func(f *work) *comb{
			"base": func(*work) *comb { return c.secret.base() },
			"peer": func(*work) *comb { return peer },
			"once": func(f *work) *comb { c.seen(f, q, &c.half); return &f.once },
		} {
			f := map[bool]*shape{false: c.secret, true: c.secretOnce}[name == "once"].work.New().(*work)
			var w *space
			switch f := f.field.(type) {
			case *planes:
				bare := *f.format // the calls find pace and units in the gap
				bare.pace, bare.units = pace{7, 7, 7}, units{wide: func(*space, int, int, int, int, int, uint64) { t.Error("wide") }}
				mul, double, steps, want := f.units.mul, f.units.double, f.units.steps, f.pace
				f.units.mul = func(w *space, d, a, b, n, period int, pace uint64) {
					if mul(w, d, a, b, n, period, pace); pace != want.mul {
						t.Error("the pace of mul")
					}
				}
				if wide := f.units.wide; wide != nil {
					f.units.wide = func(w *space, d, a, b, n, period int, pace uint64) {
						if wide(w, d, a, b, n, period, pace); pace != want.mul {
							t.Error("the pace of wide")
						}
					}
				}
				f.units.double = func(w *space, d, n int, pace uint64) {
					if double(w, d, n, pace); pace != want.double {
						t.Error("the pace of double")
					}
				}
				f.units.steps = func(w *space, d, a, b, n int, pace uint64) {
					if steps(w, d, a, b, n, pace); pace != want.steps {
						t.Error("the pace of steps")
					}
				}
				w, f.format = &f.w, &bare
			case *pairs:
				w = &f.w
			default:
				continue
			}
			if uintptr(unsafe.Pointer(w))%4096 != 0 {
				t.Error(c.name, ": the planes do not start on a page")
			}
			for k := range w {
				w[k][496-8*k-lanes] = 1
			}
			u := c.half
			x, y, powers := sum(f, side{call(f), &u}, side{})
			c.affine(f.field, x, y, powers, false)
			for k := range w {
				if slices.Max(w[k][496-8*k-lanes:]) != 1 || w[k][496-8*k-lanes] != 1 {
					t.Error(c.name, ", ", name, ": plane ", k, " is written at the place of the fields")
				}
			}
		}
	}
}
