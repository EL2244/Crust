package fastp

import (
	"math/bits"
	"runtime"
)

// An element384 is a residue below p = 2^384 − δ, δ = 2^128 + 2^96 − 2^32 + 1, in six words (chapter 9).
type element384 [6]uint64

type field384 []element384

func newField384(capacity int) field { return make(field384, capacity) }

// mul sets z = x·y, by rows. A row is two chains, over the even and the odd words of x, whose products do not
// overlap (chapter 9).
func (z *element384) mul(x, y *element384) {
	var t [12]uint64
	var t0, t1, t2, t3, t4, t5, t6, c uint64
	for i, w := range y {
		h0, l0 := bits.Mul64(x[0], w)
		h2, l2 := bits.Mul64(x[2], w)
		h4, l4 := bits.Mul64(x[4], w)
		t[i], c = bits.Add64(t0, l0, 0)
		t1, c = bits.Add64(t1, h0, c)
		t2, c = bits.Add64(t2, l2, c)
		t3, c = bits.Add64(t3, h2, c)
		t4, c = bits.Add64(t4, l4, c)
		t5, c = bits.Add64(t5, h4, c)
		t6, _ = bits.Add64(0, 0, c)
		h1, l1 := bits.Mul64(x[1], w)
		h3, l3 := bits.Mul64(x[3], w)
		h5, l5 := bits.Mul64(x[5], w)
		t0, c = bits.Add64(t1, l1, 0)
		t1, c = bits.Add64(t2, h1, c)
		t2, c = bits.Add64(t3, l3, c)
		t3, c = bits.Add64(t4, h3, c)
		t4, c = bits.Add64(t5, l5, c)
		t5, _ = bits.Add64(t6, h5, c)
	}
	t[6], t[7], t[8], t[9], t[10], t[11] = t0, t1, t2, t3, t4, t5
	// The first fold adds 2^384, which the second turns into δ. So the last carry says whether the folded value v < 2p
	// is p or more: the six words hold v + δ modulo 2^384, which is then v − p.
	c, kept := fold384((*[9]uint64)(t[3:]), 0, 1, z)
	c, kept = fold384((*[9]uint64)(t[:9]), c, 0, kept)
	if runtime.GOARCH == "arm64" {
		z = kept
	}
	z.addP(t[0], t[1], t[2], t[3], t[4], t[5], c-1)
}

// fold384 adds h·δ + bias·2^192 to the six words t[:6], for h = (t[6], t[7], t[8], h3) with a small h3, and returns the
// carry. With y = 2^64 and e = 2^32·h, h·δ = h + y²·h + (y − 1)·e (chapter 9). It hands z back, so that mul keeps it in a
// register where one is free.
func fold384(t *[9]uint64, h3, bias uint64, z *element384) (uint64, *element384) {
	if runtime.GOARCH != "arm64" { // amd64 has no register to spare, which shows on Zen 3
		z = nil
	}
	h0, h1, h2 := t[6], t[7], t[8]
	t0, c := bits.Add64(t[0], h0, 0) // h, and the top of y²·h
	t1, c := bits.Add64(t[1], h1, c)
	t2, c := bits.Add64(t[2], h2, c)
	t3, c := bits.Add64(t[3], h1, c)
	t4, c := bits.Add64(t[4], h2, c)
	top, _ := bits.Add64(h3, 0, c)
	e0, e1, e2, e3 := h0<<32, h1<<32|h0>>32, h2<<32|h1>>32, h3<<32|h2>>32
	t[0], c = bits.Sub64(t0, e0, 0) // (y − 1)·e, from word 1 on in f
	f0, c := bits.Sub64(e0, e1, c)
	f1, c := bits.Sub64(e1, e2, c)
	f2, c := bits.Sub64(e2, e3, c)
	f3, _ := bits.Sub64(e3, 0, c)
	f1, c = bits.Add64(f1, h0, 0) // the rest of y²·h and of h
	f2, c = bits.Add64(f2, h3+bias, c)
	f3, _ = bits.Add64(f3, 0, c)
	t[1], c = bits.Add64(t1, f0, 0)
	t[2], c = bits.Add64(t2, f1, c)
	t[3], c = bits.Add64(t3, f2, c)
	t[4], c = bits.Add64(t4, f3, c)
	t[5], c = bits.Add64(t[5], top, c)
	return c, z
}

// addP sets z to the words t, plus p if mask is all ones, modulo 2^384.
func (z *element384) addP(t0, t1, t2, t3, t4, t5, mask uint64) {
	var c uint64
	z[0], c = bits.Add64(t0, mask>>32, 0)
	z[1], c = bits.Add64(t1, mask<<32, c)
	z[2], c = bits.Add64(t2, mask<<1, c)
	z[3], c = bits.Add64(t3, mask, c)
	z[4], c = bits.Add64(t4, mask, c)
	z[5], _ = bits.Add64(t5, mask, c)
}

// add sets z = x + y.
func (z *element384) add(x, y *element384) {
	t0, c := bits.Add64(x[0], y[0], 0)
	t1, c := bits.Add64(x[1], y[1], c)
	t2, c := bits.Add64(x[2], y[2], c)
	t3, c := bits.Add64(x[3], y[3], c)
	t4, c := bits.Add64(x[4], y[4], c)
	t5, c := bits.Add64(x[5], y[5], c)
	top, _ := bits.Add64(0, 0, c)
	t0, c = bits.Sub64(t0, 1<<32-1, 0) // less p
	t1, c = bits.Sub64(t1, 1<<64-1<<32, c)
	t2, c = bits.Sub64(t2, 1<<64-2, c)
	t3, c = bits.Sub64(t3, 1<<64-1, c)
	t4, c = bits.Sub64(t4, 1<<64-1, c)
	t5, c = bits.Sub64(t5, 1<<64-1, c)
	top, _ = bits.Sub64(top, 0, c)
	z.addP(t0, t1, t2, t3, t4, t5, top)
}

// sub sets z = x − y.
func (z *element384) sub(x, y *element384) {
	t0, c := bits.Sub64(x[0], y[0], 0)
	t1, c := bits.Sub64(x[1], y[1], c)
	t2, c := bits.Sub64(x[2], y[2], c)
	t3, c := bits.Sub64(x[3], y[3], c)
	t4, c := bits.Sub64(x[4], y[4], c)
	t5, c := bits.Sub64(x[5], y[5], c)
	z.addP(t0, t1, t2, t3, t4, t5, -c)
}

// negate sets z = −z if mask is all ones. It is sub on z&^mask and z&mask, written out so that these, which show the
// sign, are not left on the stack (secrets.go).
func (z *element384) negate(mask uint64) {
	t0, c := bits.Sub64(z[0]&^mask, z[0]&mask, 0)
	t1, c := bits.Sub64(z[1]&^mask, z[1]&mask, c)
	t2, c := bits.Sub64(z[2]&^mask, z[2]&mask, c)
	t3, c := bits.Sub64(z[3]&^mask, z[3]&mask, c)
	t4, c := bits.Sub64(z[4]&^mask, z[4]&mask, c)
	t5, c := bits.Sub64(z[5]&^mask, z[5]&mask, c)
	z.addP(t0, t1, t2, t3, t4, t5, -c)
}

func (z *element384) setWords(w *words) { *z = element384(w[:6]) }

func (x *element384) words() (w words) {
	copy(w[:], x[:])
	return w
}

// put writes the words of x to t, step words apart.
func (x *element384) put(t []uint64, step int) {
	for j, w := range x {
		t[step*j] = w
	}
}

// pick sets x and y to the entry digit>>1 of t, negated if digit is odd.
func (x *element384) pick(y *element384, t []uint64, digit uint16) {
	e := t[12*int(digit>>1):]
	*x, *y = element384(e[:6]), element384(e[6:12])
	y.negate(-uint64(digit & 1))
}

// scan sets z to entry number index of t, and reads all of t. The entries lie in groups of four: limb j of entry i
// of a group is its word 4j + i.
func (z *element384) scan(t []uint64, index uint64) {
	*z = element384{}
	for ; len(t) >= 24; t, index = t[24:], index-4 {
		_, m0 := bits.Sub64(index, 1, 0) // 1 if index is 0
		_, m1 := bits.Sub64(index^1, 1, 0)
		_, m2 := bits.Sub64(index^2, 1, 0)
		_, m3 := bits.Sub64(index^3, 1, 0)
		group := (*[24]uint64)(t)
		for j := range z {
			z[j] |= group[4*j]&-m0 | group[4*j+1]&-m1 | group[4*j+2]&-m2 | group[4*j+3]&-m3
		}
	}
}

//go:noinline
func (f field384) mul(d, a, b vec) {
	if runtime.GOARCH == "arm64" && d.n < 0 {
		apart([256]uint64{})
	}
	for i := 0; i < d.n; i += b.n {
		for j := range b.n {
			f[d.at+i+j].mul(&f[a.at+i+j], &f[b.at+j])
		}
	}
}

func (f field384) sqr(d, a vec) { f.mul(d, a, a) }

func (f field384) add(d, a, b vec) {
	for i := range d.n {
		f[d.at+i].add(&f[a.at+i], &f[b.at+i])
	}
}

func (f field384) sub(d, a, b vec) {
	for i := range d.n {
		f[d.at+i].sub(&f[a.at+i], &f[b.at+i])
	}
}

func (f field384) mov(d, a vec) {
	if a.n > 1 {
		copy(f[d.at:d.at+d.n], f[a.at:])
		return
	}
	for i := range d.n {
		f[d.at+i] = f[a.at]
	}
}

func (f field384) set(i int, w words) { f[i].setWords(&w) }
func (f field384) get(i int) words    { return f[i].words() }
func (f field384) clear()             { clear(f) }

// table lays public entries out one after the other, and secret ones as all x, then all y, each as scan reads them.
func (f field384) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	half := (x.n + 3) / 4 * 24
	if t == nil {
		t = make([]uint64, 2*half)
	}
	for from, at := range order {
		i := int(at)
		if secret {
			f[x.at+from].put(t[i/4*24+i%4:], 4)
			f[y.at+from].put(t[half+i/4*24+i%4:], 4)
		} else {
			f[x.at+from].put(t[12*i:], 1)
			f[y.at+from].put(t[12*i+6:], 1)
		}
	}
	return t
}

func (f field384) pick(x, y vec, t []uint64, digits []uint16) {
	for i, d := range digits {
		f[x.at+i].pick(&f[y.at+i], t, d)
	}
}

func (f field384) scan(x, y vec, t []uint64, digits []uint16) {
	for i, d := range digits {
		f[x.at+i].scan(t[:len(t)/2], uint64(d&(mark-1)>>1))
		f[y.at+i].scan(t[len(t)/2:], uint64(d&(mark-1)>>1))
	}
	var spare uint64
	drain(&spare)
	f.negate(y, digits)
}

// negate negates y[i] if digits[i] is odd.
func (f field384) negate(y vec, digits []uint16) {
	for i, d := range digits {
		f[y.at+i].negate(-uint64(d & 1))
	}
}

// prime384 serves the fields in assembly, for reduce alone.
var prime384 = modulus{m: words{1<<32 - 1, 1<<64 - 1<<32, 1<<64 - 2, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1}}
