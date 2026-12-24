package fastp

import "math/bits"

// planes is a field for vector code with IFMA, which multiplies the low 52 bits of two words (chapter 10). Its
// arithmetic is in assembly. The references are the portable fields, and for double and join the forms of comb.go.
//
// A limb of w bits is fresh or loose if it is at most
//
//	        P-384         P-521
//	fresh   2^48 + 2^45   2^w + 2^13
//	loose   3·2^48 − 1    2·(2^w − 1)
//
// mul, sqr, add, sub and set give fresh limbs, and the negated entries of pick and scan loose ones. mul, add and sub take
// loose limbs; double, table and the x-coordinates of join want fresh ones (TestClasses). The generator follows the range
// of every word from these bounds on. The unit double leaves larger limbs, called raised, which only a sum takes.
type planes struct {
	w        space // first, where the allocator aligns it
	_        gap
	capacity int
	*format
	pace pace // the format's, here for the sake of the gap
	units
}

// Limb k of element i is w[k][i]. Planes start on cache lines, in different sets. The last takes the units' spills.
type space [12][stride]uint64

// A gap puts the members that follow a space in the last 16 words of a page of 4,096 bytes. At that offset in a page no
// plane stores a secret (TestGap), which a load of these words could be handed on Zen 4 (secrets.go).
type gap [(496 - 12*stride%512) % 512]uint64

const lanes, stride, spills = 4, 1032, 200

type format struct {
	p     modulus    // for reduce alone
	at    []int      // the lowest bit of each limb
	order []int      // the limbs from the lowest up
	mask  [11]uint64 // 2^w − 1 for a limb of w bits
	fold  [11]uint64 // 2^384 or 2^521 modulo p
	bias  [11]uint64 // the multiple of p from which an entry is taken to negate it
	pace  pace
	units
}

// ifma_amd64.go says what the units do.
type units struct {
	mul, wide func(w *space, d, a, b, n, period int, pace uint64)
	sum       func(w *space, d, a, b, n int, sign uint64)
	move      func(w *space, d, b, n, step int)
	scan      func(w *space, d, a int, digits []uint16, t []uint64)
	double    func(w *space, d, n int, pace uint64)
	steps     func(w *space, d, a, b, n int, pace uint64)
}

// A pace says for three units which multiplications are followed by a fence. The units count down the turns, or the
// elements block by block, and a fence is set where the count has none of the low 32 bits of the pace.
// If the top bit, drained, is set, those of P-521 end in 40 stores of 32 zero bytes, a number chosen by timing. After a unit
// Go loads the address of the goroutine, and on Zen 4 that load can get a word that a product has just stored.
type pace struct{ mul, double, steps uint64 }

const always, everySecondTurn, everyFourthTurn, never, drained = 0, 1, 3, 1<<32 - 1, 1 << 63

const mask47, mask48 = 1<<47 - 1, 1<<48 - 1

var format384 = &format{
	p:  prime384,
	at: []int{0, 48, 96, 144, 192, 240, 288, 336}, order: []int{0, 1, 2, 3, 4, 5, 6, 7},
	fold: [11]uint64{1<<48 - 1<<32 + 1, mask48, 1 << 32},
	mask: [11]uint64{mask48, mask48, mask48, mask48, mask48, mask48, mask48, mask48}, bias: threeP384}

// The limbs of P-521 are numbered by their exponent in the ring Z[t]/(t^11 − 2), so the one above limb k in the order of
// bits is k + 7 modulo 11 (chapter 9).
var format521 = &format{
	p:  modulus{m: words{1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<9 - 1}},
	at: []int{0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143}, order: []int{0, 7, 3, 10, 6, 2, 9, 5, 1, 8, 4},
	fold: [11]uint64{1},
	mask: mask521, bias: twoP521}

// In 3p each limb of P-384 but the last has borrowed 2 from the next. TestPlanesConstants checks the sums.
var (
	mask521 = [11]uint64{mask48, mask48, mask48, mask48, mask47, mask47, mask47, mask47, mask47, mask47, mask47}
	twoP521 = [11]uint64{2 * mask48, 2 * mask48, 2 * mask48, 2 * mask48,
		2 * mask47, 2 * mask47, 2 * mask47, 2 * mask47, 2 * mask47, 2 * mask47, 2 * mask47}
	threeP384 = [11]uint64{0x20002fffffffd, 0x1fffffffffffe, 0x2fffcfffffffb, 0x2fffffffffffd,
		0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd}
)

func (f *format) newField(capacity int) field {
	if capacity > stride-lanes {
		panic("fastp: internal error: workspace larger than stride")
	}
	return &planes{format: f, capacity: capacity, pace: f.pace, units: f.units}
}

// run returns v.at, after a check that n elements lie within the capacity, and so a register's width behind them in the
// planes.
func (f *planes) run(v vec, n int) int {
	_ = f.w[0][v.at : v.at+n : f.capacity]
	return v.at
}

// mul, products, sqr, add, sub and mov do not check the stack, which would load through the address of the goroutine
// (pace; TestNoSplit). Other functions do.
//
//go:nosplit
func (f *planes) mul(d, a, b vec) {
	if b.n == 1 || b.n%lanes == 0 || b.n == d.n {
		f.products(f.run(d, d.n), f.run(a, d.n), f.run(b, b.n), d.n, b.n)
		return
	}
	for i := 0; i < d.n; i += b.n {
		f.products(f.run(d, i+b.n)+i, f.run(a, i+b.n)+i, f.run(b, b.n), b.n, b.n)
	}
}

// products has runs of eight elements made in 512 bits, if there is a unit for that.
//
//go:nosplit
func (f *planes) products(d, a, b, n, period int) {
	if m := n &^ 7; m > 0 && f.wide != nil && (period == 1 || period == n || period%8 == 0) {
		f.wide(&f.w, d, a, b, m, period, f.pace.mul)
		if m == n {
			return
		}
		d, a, b, n = d+m, a+m, b+m%period, n-m
	}
	f.units.mul(&f.w, d, a, b, n, period, f.pace.mul)
}

//go:nosplit
func (f *planes) sqr(d, a vec) { f.products(f.run(d, d.n), f.run(a, d.n), a.at, d.n, d.n) }

//go:nosplit
func (f *planes) add(d, a, b vec) { f.sum(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, d.n), d.n, 0) }

//go:nosplit
func (f *planes) sub(d, a, b vec) {
	f.sum(&f.w, f.run(d, d.n), f.run(a, d.n), f.run(b, d.n), d.n, 1<<64-1)
}

//go:nosplit
func (f *planes) mov(d, a vec) {
	if a.n == 1 {
		f.move(&f.w, f.run(d, d.n), f.run(a, 1), d.n, 0)
		return
	}
	f.move(&f.w, f.run(d, d.n), f.run(a, d.n), d.n, 1)
}

// double carries the state after the unit, which leaves it raised.
func (f *planes) double(state vec, n int) {
	if n < 1 {
		panic("fastp: internal error: no doubling")
	}
	f.units.double(&f.w, f.run(state, 16), n, f.pace.double)
	f.mov(state.slice(8, 12), zero)
	f.add(state.slice(4, 8), state.slice(4, 8), state.slice(8, 12))
}

// join runs the unit on the state (z, e, X, w, b). There b = x·z looks ahead to the column that comes, and Y = w − y·e
// still lacks its term in the y of the column before.
func (f *planes) join(r, xs, ys, scratch vec) {
	if xs.n < 1 {
		panic("fastp: internal error: no column")
	}
	z, e, x, w, b := scratch.elem(15), scratch.elem(16), scratch.elem(17), scratch.elem(18), scratch.elem(19)
	before, behind := xs.elem(-1), ys.elem(xs.n)
	f.mov(before, zero)
	f.mov(behind, zero)
	f.add(z, r.elem(2), zero)
	f.add(e, r.elem(3), zero)
	f.add(x, r.elem(0), zero)
	f.add(w, r.elem(1), zero)
	f.mul(b, xs.elem(xs.n-1), z)
	f.steps(&f.w, f.run(scratch, 20), f.run(xs, xs.n), f.run(ys, xs.n), xs.n, f.pace.steps)
	f.add(r.elem(0), x, zero)
	f.mul(r.elem(1), ys.elem(0), e)
	f.sub(r.elem(1), w, r.elem(1))
	f.mov(r.slice(2, 4), scratch.slice(15, 17))
}

// split cuts w into limbs.
func (f *format) split(l *[11]uint64, w *words) {
	for k, at := range f.at {
		l[k] = (w[at/64]>>(at%64) | w[at/64+1]<<1<<(63-at%64)) & f.mask[k]
	}
}

// merge returns the residue below p of the limbs l, which it changes. What lies above the last limb is folded back, so
// that the sum stays below 2p, and then it carries from limb to limb in the order of bits.
func (f *format) merge(l *[11]uint64) (w words) {
	last := f.order[len(f.order)-1]
	over, carry := l[last]>>bits.Len64(f.mask[last]), uint64(0)
	l[last] &= f.mask[last]
	for _, k := range f.order {
		x, at := l[k]+over*f.fold[k]+carry, uint(f.at[k])
		if carry = x >> (bits.Len64(f.mask[k]) % 64); k != last {
			x &= f.mask[k]
		}
		w[at/64] |= x << (at % 64)
		w[at/64+1] |= x >> 1 >> (63 - at%64)
	}
	return f.p.reduce(&w)
}

func (f *planes) set(i int, w words) {
	var l [11]uint64
	f.split(&l, &w)
	f.run(vec{i, 1}, 1)
	for k := range f.at {
		f.w[k][i] = l[k]
	}
}

func (f *planes) get(i int) words {
	var l [11]uint64
	for k := range f.at {
		l[k] = f.w[k][i]
	}
	return f.merge(&l)
}

// table lays public points out one after the other, and secret ones in groups of eight, limb by limb. x.n is a power of two.
func (f *planes) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	limbs, size := len(f.at), max(x.n, 2*lanes)
	if t == nil {
		t = make([]uint64, 2*limbs*size)
	}
	for i := range 2 * x.n {
		from, at := [2]vec{x, y}[i%2].at+i/2, int(order[i/2])
		for k := range limbs {
			if secret {
				t[at/8*16*limbs+(i%2*limbs+k)*8+at%8] = f.w[k][from]
			} else {
				t[(2*at+i%2)*limbs+k] = f.w[k][from]
			}
		}
	}
	return t
}

// entry sets x and y to the limbs of the entry of a public table that d names.
func (f *format) entry(x, y *[11]uint64, t []uint64, d uint16) {
	limbs := len(f.at)
	e, sign := t[2*limbs*int(d>>1):], -uint64(d&1)
	ex, ey := e[:limbs], e[limbs:][:limbs]
	for k, b := range f.bias[:limbs] {
		x[k], y[k] = ex[k], (ey[k]^sign)+((b+1)&sign)
	}
}

func (f *planes) pick(x, y vec, t []uint64, digits []uint16) {
	var lx, ly [11]uint64
	f.run(x, len(digits))
	f.run(y, len(digits))
	for i, d := range digits {
		f.entry(&lx, &ly, t, d)
		tx, ty := x.at+i, y.at+i
		for k, w := range lx[:len(f.at)] {
			f.w[k][tx], f.w[k][ty] = w, ly[k]
		}
	}
}

func (f *planes) scan(x, y vec, t []uint64, digits []uint16) {
	if len(digits) > 255 || len(t) == 0 || len(t)%(16*len(f.at)) != 0 {
		panic("fastp: internal error: digits or table out of range")
	}
	f.units.scan(&f.w, f.run(x, len(digits)), f.run(y, len(digits)), digits, t)
}

func (f *planes) clear() {
	f.mul(one, zero, zero) // these overwrite the registers that the units use
	f.add(one, zero, zero)
	n := f.capacity // read once, and cleared in halves: this form was chosen by timing on Zen 4
	for k := range f.at {
		clear(f.w[k][:n/2])
		clear(f.w[k][n/2 : n])
	}
	clear(f.w[11][:spills/2])
	clear(f.w[11][spills/2 : spills])
}
