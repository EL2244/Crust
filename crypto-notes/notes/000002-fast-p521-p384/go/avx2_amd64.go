//go:build !purego

package fastp

import "golang.org/x/sys/cpu"

// _asm writes avx2_amd64.s: go generate -C _asm

// Without IFMA, lanes still beat compiled code on general registers; README.md, Assembly, has the
// gain. The multiplications set the flags of MXCSR, as in ifma_amd64.go (secrets.go, Multipliers).

// pairs is a field for AVX2, which multiplies the low 32 bits of two words (chapter 10). A word of plane j has two
// signed limbs: number j in its low half and j + planes in its high half. P-384 has 16 limbs of 24 bits. P-521 has 20
// of 26 bits, the last of 27, and holds x/2. Plane 10 of w is the products' scratch.
//
// The limbs of elements lie within ±u, for u = 2^24 + 2^16 or 2^26 + 2^16, and the last of P-521 within ±2u. Sums
// carry, so weights do not grow. Products have limbs within ±(2^23 + 2^16) on P-384, and in [0, u] on P-521, the last in
// [0, 2u]. double and step multiply sums of these, whose ranges the generator follows.
//
// The references of the units are math/big and the chains of comb.go (TestFields, TestPairsChains).
type pairs struct {
	w        space // first, where the allocator aligns it
	_        gap
	capacity int
	*pairing
}

type pairing struct {
	p             *modulus // only m is set, which is all that reduce reads
	planes, width int
	halved        bool
	twoP          [20]int64
	mul           func(w *space, d, a, b, n int, step uint64)
	sum           func(w *space, d, a, b, n int, sign uint64)
	move          func(w *space, d, a, n int, step uint64)
	scan          func(w *space, d, n int, t []uint64, digits []uint16, negate uint64)
	double        func(w *space, d, n int)
	step          func(w *space, d, x, y, n int)
}

func useAVX2() {
	if cpu.X86.HasAVX && cpu.X86.HasAVX2 && cpu.X86.HasBMI1 && cpu.X86.HasBMI2 {
		f384 := &pairing{p: &format384.p, planes: 8, width: 24, mul: mulPairs384, sum: sumPairs384, move: movePairs384,
			scan: scanPairs384, double: doublePairs384, step: stepPairs384}
		f521 := &pairing{p: &format521.p, planes: 10, width: 26, halved: true, mul: mulPairs521, sum: sumPairs521,
			move: movePairs521, scan: scanPairs521, double: doublePairs521, step: stepPairs521}
		for _, f := range []*pairing{f384, f521} {
			for k := range 2 * f.planes {
				f.twoP[k] = 2 * f.limb(&f.p.m, k)
			}
		}
		configs384 = append(configs384, config{name: "avx2", newField: f384.newField, units: true})
		configs521 = append(configs521, config{name: "avx2", newField: f521.newField, units: true})
	}
}

func (f *pairing) newField(capacity int) field {
	if capacity > stride-lanes {
		panic("fastp: internal error: a workspace is longer than the planes")
	}
	return &pairs{pairing: f, capacity: capacity}
}

// limb returns limb k of a number below p. The last takes all that is left.
func (f *pairing) limb(w *words, k int) int64 {
	at := f.width * k
	x := w[at/64]>>(at%64) | w[at/64+1]<<1<<(63-at%64)
	if k < 2*f.planes-1 {
		x &= 1<<f.width - 1
	}
	return int64(x)
}

// run is planes.run.
func (f *pairs) run(v vec, n int) int {
	_ = f.w[0][v.at : v.at+n : f.capacity]
	return v.at
}

func (f *pairs) mul(d, a, b vec) {
	if b.n == 1 {
		f.pairing.mul(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, 1), d.n, 0)
		return
	}
	for i := 0; i < d.n; i += b.n {
		f.pairing.mul(&f.w, f.run(d, i+b.n)+i, f.run(a, i+b.n)+i, f.run(b, b.n), b.n, 1)
	}
}

func (f *pairs) sqr(d, a vec)    { f.pairing.mul(&f.w, f.run(d, d.n), f.run(a, d.n), a.at, d.n, 1) }
func (f *pairs) add(d, a, b vec) { f.sum(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, d.n), d.n, 0) }
func (f *pairs) sub(d, a, b vec) {
	f.sum(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, d.n), d.n, 1<<64-1)
}

func (f *pairs) mov(d, a vec) {
	if a.n == 1 && d.n > 1 {
		f.move(&f.w, f.run(d, d.n), f.run(a, 1), d.n, 0)
		return
	}
	f.move(&f.w, f.run(d, d.n), f.run(a, d.n), d.n, 1)
}

func (f *pairs) double(state vec, n int) {
	if n < 1 {
		panic("fastp: internal error: no doubling")
	}
	f.pairing.double(&f.w, f.run(state, 3*lanes), n)
}

// join runs stepping of _asm/avx2.go on (z, e, X, w, b) = (F², F³, X, Y, x·F²). The zero behind ys makes N = w at first.
func (f *pairs) join(r, xs, ys, scratch vec) {
	if xs.n < 1 {
		panic("fastp: internal error: no column")
	}
	w := scratch.elem(18)
	f.mov(xs.elem(-1), zero)
	f.mov(ys.elem(ys.n), zero)
	f.mov(scratch.slice(15, 17), r.slice(2, 4))
	f.mov(scratch.slice(17, 19), r.slice(0, 2))
	f.mul(scratch.elem(19), xs.elem(xs.n-1), r.elem(2))
	f.step(&f.w, f.run(scratch, 6*lanes), f.run(xs, xs.n), f.run(ys, xs.n+1), xs.n)
	f.mov(r.slice(2, 4), scratch.slice(15, 17))
	f.add(r.elem(0), scratch.elem(17), zero)
	f.mul(r.elem(1), ys.elem(0), r.elem(3))
	f.sub(r.elem(1), w, r.elem(1))
}

// split cuts x into planes.
func (f *pairing) split(l *[10]uint64, x *words) {
	w := *x
	if f.halved {
		w.halve(&f.p.m)
	}
	for j := range f.planes {
		l[j] = uint64(f.limb(&w, j) | f.limb(&w, j+f.planes)<<32)
	}
}

// merge returns the residue below p. It adds 2p, carries from limb to limb and reduces from below 4p.
func (f *pairing) merge(l *[10]uint64) (w words) {
	var carry int64
	for h := range 2 {
		for j, pair := range l[:f.planes] {
			k := h*f.planes + j
			x, at := int64(int32(pair>>(32*h)))+f.twoP[k]+carry, uint(f.width*k)
			carry = x >> (f.width % 64) // % 64 spares a check of the count
			if k < 2*f.planes-1 {
				x &= 1<<(f.width%64) - 1
			}
			w[at/64] |= uint64(x) << (at % 64)
			w[at/64+1] |= uint64(x) >> 1 >> (63 - at%64)
		}
	}
	for range 3 {
		w = f.p.reduce(&w)
	}
	if f.halved {
		w.add(&w, &w)
		w = f.p.reduce(&w)
	}
	return w
}

func (f *pairs) set(i int, w words) {
	var l [10]uint64
	f.split(&l, &w)
	f.run(vec{i, 1}, 1)
	for j := range f.planes {
		f.w[j][i] = l[j]
	}
}

func (f *pairs) get(i int) words {
	var l [10]uint64
	for j := range f.planes {
		l[j] = f.w[j][i]
	}
	return f.merge(&l)
}

// weave returns the low limbs of four words, and then the high ones.
func weave(a, b, c, d uint64) [4]uint64 {
	return [4]uint64{a<<32>>32 | b<<32, c<<32>>32 | d<<32, a>>32 | b>>32<<32, c>>32 | d>>32<<32}
}

// table lays public points out one after the other. Secret ones, 64 at most, are woven in groups of four, all x and then
// all y.
func (f *pairs) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	half := (x.n + 3) / 4 * 4 * f.planes
	if t == nil {
		t = make([]uint64, 2*half)
	}
	if secret {
		var from [64]uint16 // the point for each entry
		for i, at := range order[:x.n] {
			from[at] = uint16(i)
		}
		f.woven(t, x.at, y.at, from[:(x.n+3)/4*4])
		return t
	}
	for i, at := range order[:x.n] {
		e := t[2*f.planes*int(at):][:2*f.planes]
		for j := range f.w[:f.planes] {
			e[j], e[f.planes+j] = f.w[j][x.at+i], f.w[j][y.at+i]
		}
	}
	return t
}

// woven writes a table for scan.
func (f *pairs) woven(t []uint64, x, y int, from []uint16) {
	half := len(t) / 2
	for h := range 2 {
		v := x + h*(y-x)
		for at := 0; at < len(from); at += 4 {
			for j := range f.w[:f.planes] {
				p := f.w[j][v:]
				*(*[4]uint64)(t[h*half+at*f.planes+4*j:]) = weave(p[from[at]], p[from[at+1]], p[from[at+2]], p[from[at+3]])
			}
		}
	}
}

// entry sets (x, y) to entry d>>1 of t, negated if d is odd.
func (f *pairing) entry(x, y *[10]uint64, t []uint64, d uint16) {
	e, sign := t[2*f.planes*int(d>>1):][:2*f.planes], -uint64(d&1)
	for j := range f.planes {
		w := e[f.planes+j] ^ sign
		x[j], y[j] = e[j], uint64(uint32(w-sign))|(w>>32-sign)<<32
	}
}

func (f *pairs) pick(x, y vec, t []uint64, digits []uint16) {
	var ex, ey [10]uint64
	f.run(x, len(digits))
	f.run(y, len(digits))
	for i, d := range digits {
		f.entry(&ex, &ey, t, d)
		for j := range f.w[:f.planes] {
			f.w[j][x.at+i], f.w[j][y.at+i] = ex[j], ey[j]
		}
	}
}

func (f *pairs) scan(x, y vec, t []uint64, digits []uint16) {
	if group := 8 * f.planes; len(t) == 0 || len(t)%group != 0 || len(t) > 16*group {
		panic("fastp: internal error: a table has another size than scan takes")
	}
	for i := 0; i < len(digits); i += lanes {
		m, eight := min(lanes, len(digits)-i), digits[i:i+2*lanes]
		f.pairing.scan(&f.w, f.run(x, i+m)+i, m, t[:len(t)/2], eight, 0)
		f.pairing.scan(&f.w, f.run(y, i+m)+i, m, t[len(t)/2:], eight, 1)
	}
}

func (f *pairs) clear() {
	for j := range f.planes {
		clear(f.w[j][:f.capacity])
	}
	clear(f.w[scratchPlane][:scratchWords])
}

// The units take places and counts of elements. mul, sum, move and scan write the n ≥ 0 elements from d on, where n ≤ 4
// for scan. They work on whole fours, so they read up to four elements behind each run, and write those behind d back as
// they were. The result may lie on an operand, or apart. mul sets d[i] = a[i]·b[i·step] and move d[i] = a[i·step], for
// step 0 or 1. sum adds if sign is 0 and subtracts if it is all ones. scan reads all of t, 1 to 16 groups, and eight
// digits, of which it uses bits 0 to 6 of four. It negates if digits[i]&negate is 1, for negate 0 or 1. All operands are
// elements, as pairs says, but a of sum, which may be a sum of two products, and those below.
//
// double and step take n ≥ 1 turns. double works on d[4] to d[7], which have to be products, and overwrites d[0] to
// d[11]. step works on d[15] to d[19], of which the last has to be a product, overwrites d[0] to d[23], and reads x[−1]
// to x[n − 1] and y[0] to y[n]. It leaves d[17] and d[18] as sums of two products. mul, double and step leave secrets in
// the first scratchWords of their plane. The generator reads the two constants below.

const scratchPlane, scratchWords = 10, 272

//go:noescape
func mulPairs384(w *space, d, a, b, n int, step uint64)

//go:noescape
func sumPairs384(w *space, d, a, b, n int, sign uint64)

//go:noescape
func movePairs384(w *space, d, a, n int, step uint64)

//go:noescape
func scanPairs384(w *space, d, n int, t []uint64, digits []uint16, negate uint64)

//go:noescape
func doublePairs384(w *space, d, n int)

//go:noescape
func stepPairs384(w *space, d, x, y, n int)

//go:noescape
func mulPairs521(w *space, d, a, b, n int, step uint64)

//go:noescape
func sumPairs521(w *space, d, a, b, n int, sign uint64)

//go:noescape
func movePairs521(w *space, d, a, n int, step uint64)

//go:noescape
func scanPairs521(w *space, d, n int, t []uint64, digits []uint16, negate uint64)

//go:noescape
func doublePairs521(w *space, d, n int)

//go:noescape
func stepPairs521(w *space, d, x, y, n int)
