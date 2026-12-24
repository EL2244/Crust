//go:build !purego

package fastp

import (
	"unsafe"

	"golang.org/x/sys/cpu"
)

// _asm/arm64 writes trios_arm64.s, with the layout of trioSpace built in: go generate -C _asm/arm64

// trios is the field for arm64, named after its three multiplications at once. The compiler emits no vector code, and
// leaves the vector multipliers idle. The units make three or four multiplications at once: two side by side in vector
// registers, by SVE2 (chapter 10) or NEON, and the others in general registers. Benchmark times the calls on these units
// and on the portable fields (README.md, Assembly).
//
// Limbs have signs. All methods take and return, on P-521, nine limbs at the bits 58i within 2^57 + 2^7 of zero, the last
// within 2^56 + 2^7, and on P-384 eight at the bits 48i within 2^48 + 2^44. There only pick, scan and mov return limbs
// below −2^44, and double and join do not take such in their state and in r. ranges.go in _asm/arm64 checks the units.
type trios struct {
	w        trioSpace
	x, y     [9]uint64 // limbs on their way, which are to stay off the stack
	capacity int
	*trioFormat
}

const trioStride, spareTrio = 680, trioStride - 8

// Limb k of element i is planes[k][i]. The units keep aside and the elements from spareTrio on to themselves. They read
// up to two elements before a run, which the padding allows at the start of planes, and three behind it.
type trioSpace struct {
	aside  [186]uint64 // begins with an addend for products, which is zero between calls
	sve    uint64      // not zero if the core has SVE2
	digits [4]uint16
	_      [4]uint64
	planes [9][trioStride]uint64
}

// trioLayout compiles only with the numbers built into trios_arm64.s.
const trioLayout = -uint((unsafe.Offsetof(trioSpace{}.sve) ^ 1488) | (unsafe.Offsetof(trioSpace{}.planes) ^ 1536) | (trioStride ^ 680))

type trioFormat struct {
	limbs int
	sve   uint64
	mul   func(w *trioSpace, d, a, b, n, period int)
	twice func(w *trioSpace, s, n int)
	steps func(w *trioSpace, s, x, y, n int)
	sum   func(w *trioSpace, d, a, b, n int, sign uint64)
	move  func(w *trioSpace, d, a, n, step int)
	scan  func(w *trioSpace, d int, t []uint64, digits []uint16, negate uint64)
}

func trios384(sve uint64) *trioFormat {
	return &trioFormat{8, sve, products384, double384, steps384, sum384, move384, scan384}
}

func trios521(sve uint64) *trioFormat {
	return &trioFormat{9, sve, products521, double521, steps521, sum521, move521, scan521}
}

func init() {
	clearRegisters = zeroRegistersArm
	configs384 = append(configs384, config{name: "words", newField: newWords384, units: true})
	// Limbs of 48 bits pass for addresses once in 2^16, and Apple's M2 would load from them, under any system. Apple's
	// cores (0x61) have no SVE. Where the system reports neither SVE nor the maker, as on Windows, P-384 stays with words.
	if cpu.ARM64.HasSVE || cpu.ARM64.HasCPUID && implementer() != 0x61 {
		configs384 = append(configs384, config{name: "neon", newField: trios384(0).newField, units: true})
	}
	configs521 = append(configs521, config{name: "neon", newField: trios521(0).newField, units: true})
	if hasSVE2() {
		configs384 = append(configs384, config{name: "sve2", newField: trios384(1).newField, units: true})
		configs521 = append(configs521, config{name: "sve2", newField: trios521(1).newField, units: true})
	}
}

// hasSVE2 asks for both, since Linux before 6.14 reports SVE2 on cores that have it in streaming mode only, like Apple's M4.
func hasSVE2() bool { return cpu.ARM64.HasSVE && cpu.ARM64.HasSVE2 }

// split cuts w into limbs.
func (f *trioFormat) split(l *[9]uint64, w *words) {
	if f.limbs == 8 {
		for k := range 8 {
			l[k] = (w[48*k/64]>>(48*k%64) | w[48*k/64+1]<<1<<(63-48*k%64)) & mask48
		}
		return
	}
	var carry uint64
	(*element521)(l).setWords(w)
	for k := range 9 {
		width := 58 - k/8
		x := l[k] + carry + 1<<(width-1)
		l[k], carry = x&(1<<width-1)-1<<(width-1), x>>width
	}
	l[0] += carry
}

// merge returns the residue below p of the limbs l, to which it adds 2p.
func (f *trioFormat) merge(l *[9]uint64) (w words) {
	if f.limbs == 9 {
		for k := range l {
			l[k] += 2 * (mask58 >> (k / 8))
		}
		return (*element521)(l).words()
	}
	l[7] += 2 << 48
	for k := range 7 {
		l[k], l[k+1] = l[k]&mask48, l[k+1]+uint64(int64(l[k])>>48)
	}
	for k := range 6 { // three words from four limbs
		from, by := k+k/3, 16*(k%3)
		w[k] = l[from]>>by | l[from+1]<<(48-by)
	}
	w[6] = l[7] >> 48
	w.sub(&w, &words{0xfffffffe00000002, 1<<33 - 1, 2}) // 2·(2^384 − p)
	for range 3 {                                       // from below 4p
		w = prime384.reduce(&w)
	}
	return w
}

func (f *trioFormat) newField(capacity int) field {
	if capacity > spareTrio-4 {
		panic("fastp: internal error: workspace larger than stride")
	}
	return &trios{w: trioSpace{sve: f.sve}, capacity: capacity, trioFormat: f}
}

// run returns v.at, after a check that n elements lie within the capacity.
func (f *trios) run(v vec, n int) int {
	_ = f.w.planes[0][v.at : v.at+n : f.capacity]
	return v.at
}

func (f *trios) mul(d, a, b vec) {
	n := d.n
	if b.n > 1 && b.n%(12-f.limbs) != 0 { // the unit takes three elements a turn on P-521, and four on P-384
		n = b.n
	}
	for i := 0; i < d.n; i += n {
		f.trioFormat.mul(&f.w, f.run(d, i+n)+i, f.run(a, i+n)+i, f.run(b, b.n), n, b.n)
	}
}

func (f *trios) sqr(d, a vec) { f.mul(d, a, a.slice(0, d.n)) }

func (f *trios) add(d, a, b vec) {
	if d.n > 0 {
		f.sum(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, d.n), d.n, 0)
	}
}

func (f *trios) sub(d, a, b vec) {
	if d.n > 0 {
		f.sum(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, d.n), d.n, 1<<64-1)
	}
}

func (f *trios) mov(d, a vec) {
	if step := min(a.n-1, 1); d.n > 0 {
		f.move(&f.w, f.run(d, d.n), f.run(a, 1+step*(d.n-1)), d.n, step)
	}
}

func (f *trios) double(state vec, n int) {
	if n > 0 {
		f.twice(&f.w, f.run(state, 16), n)
	}
}

// join keeps its state where the unit's rounds leave it (steps in trios_arm64.s). The last turn reads xs[−1], set to zero.
func (f *trios) join(r, xs, ys, s vec) {
	if xs.n < 1 {
		panic("fastp: internal error: no column")
	}
	e, X, b, Y, z, hh := s.elem(10), s.elem(12), s.elem(13), s.elem(15), s.elem(16), s.elem(17)
	f.mov(xs.elem(-1), zero)
	f.mov(X, r.elem(0))
	f.mov(s.slice(15, 17), r.slice(1, 3))
	f.mov(e, r.elem(3))
	f.mul(b, xs.elem(xs.n-1), z)
	f.sub(hh, b, X)
	f.sqr(hh, hh)
	f.steps(&f.w, f.run(s, 24), f.run(xs.elem(-1), xs.n+1)+1, f.run(ys, xs.n), xs.n)
	f.mov(r.elem(0), X)
	f.mov(r.slice(1, 3), vec{Y.at, 2})
	f.mov(r.elem(3), e)
}

func (f *trios) set(i int, w words) {
	f.run(vec{i, 1}, 1)
	f.split(&f.x, &w)
	for k := range f.limbs {
		f.w.planes[k][i] = f.x[k]
	}
}

//go:noinline
func (f *trios) get(i int) (w words) {
	if i < 0 {
		apart([256]uint64{})
	}
	f.run(vec{i, 1}, 1)
	for k := range f.limbs {
		f.x[k] = f.w.planes[k][i]
	}
	w = f.merge(&f.x) // assigned, as in modulus.inverse
	return w
}

// table lays public entries out one after the other, and secret ones as all x, then all y, in groups of four limb by limb.
func (f *trios) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	half := (x.n + 3) / 4 * 4 * f.limbs
	if t == nil {
		t = make([]uint64, 2*half)
	}
	for i, at := range order[:x.n] {
		first, second, step := 2*f.limbs*int(at), (2*int(at)+1)*f.limbs, 1
		if secret {
			first = int(at)/4*4*f.limbs + int(at)%4
			second, step = half+first, 4
		}
		for k := range f.limbs {
			t[first+k*step], t[second+k*step] = f.w.planes[k][x.at+i], f.w.planes[k][y.at+i]
		}
	}
	return t
}

// entry sets x and y to the entry d>>1 of t, negated if d is odd.
func (f *trioFormat) entry(x, y *[9]uint64, t []uint64, d uint16) {
	e, sign := t[2*f.limbs*int(d>>1):][:2*f.limbs], -uint64(d&1)
	for k := range f.limbs {
		x[k], y[k] = e[k], (e[f.limbs+k]^sign)-sign
	}
}

func (f *trios) pick(x, y vec, t []uint64, digits []uint16) {
	f.run(x, len(digits))
	f.run(y, len(digits))
	for i, d := range digits {
		f.entry(&f.x, &f.y, t, d)
		for k := range f.limbs {
			f.w.planes[k][x.at+i], f.w.planes[k][y.at+i] = f.x[k], f.y[k]
		}
	}
}

// scan reads four entries a call, and wants at least four digits. The last call starts early if fewer are left.
func (f *trios) scan(x, y vec, t []uint64, digits []uint16) {
	if len(digits) < 4 || len(t) == 0 || len(t) > 512*f.limbs || len(t)%72 != 0 && f.limbs == 9 || len(t)%64 != 0 && f.limbs == 8 {
		panic("fastp: internal error: digits or table out of range")
	}
	for i := 0; i < len(digits); i += 4 {
		at := min(i, len(digits)-4)
		f.w.digits = [4]uint16(digits[at:]) // as one word
		f.trioFormat.scan(&f.w, f.run(x, at+4)+at, t[:len(t)/2], f.w.digits[:], 0)
		f.trioFormat.scan(&f.w, f.run(y, at+4)+at, t[len(t)/2:], f.w.digits[:], 1)
	}
}

// clear calls nothing, so that f stays in its register (secrets.go).
func (f *trios) clear() {
	for k := range f.limbs {
		for i := 0; i < f.capacity; i += 8 {
			clear(f.w.planes[k][i:][:8])
		}
		clear(f.w.planes[k][spareTrio:])
	}
	for i := 0; i < len(f.w.aside); i += 6 {
		clear(f.w.aside[i:][:6])
	}
	clear(f.w.digits[:])
	clear(f.x[:])
	clear(f.y[:])
}

// The units, with limbs in and out as above. n is at least 1. What they leave aside and in spare elements follows their
// operands, and clear zeroes it.
//
//	unit      reference        reads                                         writes  may overlap
//	products  field.mul        a[:n], b[:period]                             d[:n]   d = a; d = b if period is n; a single b in d
//	sum       field.add, sub   a[:n], b[:n]                                  d[:n]   d = a, d = b
//	move      field.mov        a[:n], or a[0] if step is 0                   d[:n]
//	double    frame.double     s[4:8]                                        s[:16]
//	steps     frame.steps      s[10], s[12:14], s[15:18], x[−1:n−1], y[:n]   s[:24]
//	scan      field.scan       t, of 4j ≤ 256 entries, and four digits       d[:4]
//
// A period is 1, n, or a multiple of 3 (P-521) or 4 (P-384) that divides n. A sign is 0 or all ones, negate 0 or 1.
// products, sum and move read up to three elements behind a run, products two before it; products, double and steps
// write aside, products also the spare elements.

//go:noescape
func products384(w *trioSpace, d, a, b, n, period int)

//go:noescape
func sum384(w *trioSpace, d, a, b, n int, sign uint64)

//go:noescape
func double384(w *trioSpace, s, n int)

//go:noescape
func steps384(w *trioSpace, s, x, y, n int)

//go:noescape
func scan384(w *trioSpace, d int, t []uint64, digits []uint16, negate uint64)

//go:noescape
func products521(w *trioSpace, d, a, b, n, period int)

//go:noescape
func sum521(w *trioSpace, d, a, b, n int, sign uint64)

//go:noescape
func double521(w *trioSpace, s, n int)

//go:noescape
func steps521(w *trioSpace, s, x, y, n int)

//go:noescape
func scan521(w *trioSpace, d int, t []uint64, digits []uint16, negate uint64)

//go:noescape
func move384(w *trioSpace, d, a, n, step int)

//go:noescape
func move521(w *trioSpace, d, a, n, step int)
