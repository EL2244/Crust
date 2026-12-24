package fastp

import (
	"math/bits"
	"runtime"
)

// An element521 is a number modulo p = 2^521 − 1 in nine limbs at the bits 58i, so that 2^(58·9) = 2 (chapter 9).
// An element of weight w has limbs of at most w·(2^58 + 2^14), the last half of that.
type element521 [9]uint64

const mask58 = 1<<58 - 1

// A uint128 is a column of a product. Sums wrap modulo 2^128; a finished column is below 17·7·24·2^116 < 2^128.
type uint128 struct{ hi, lo uint64 }

func mul64(x, y uint64) uint128 {
	hi, lo := bits.Mul64(x, y)
	return uint128{hi, lo}
}

func (a uint128) mulAdd(x, y uint64) uint128 {
	hi, lo := bits.Mul64(x, y)
	lo, c := bits.Add64(a.lo, lo, 0)
	hi, _ = bits.Add64(a.hi, hi, c)
	return uint128{hi, lo}
}

func (a uint128) add(b uint128) uint128 {
	lo, c := bits.Add64(a.lo, b.lo, 0)
	hi, _ := bits.Add64(a.hi, b.hi, c)
	return uint128{hi, lo}
}

func (a uint128) sub(b uint128) uint128 {
	lo, c := bits.Sub64(a.lo, b.lo, 0)
	hi, _ := bits.Sub64(a.hi, b.hi, c)
	return uint128{hi, lo}
}

// high returns a without its low 58 bits.
func (a uint128) high() uint128 { return uint128{a.hi >> 58, a.hi<<6 | a.lo>>58} }

// block multiplies the 3×3 Toeplitz matrix with the diagonals d0 (top right) to d4 by the vector x. It is a function of
// its own since the compiler keeps nine products in registers, but not 54. It hands a back,
// like fold384.
func block(a *element521, d0, d1, d2, d3, d4, x0, x1, x2 uint64) (c0, c1, c2 uint128, _ *element521) {
	c0 = mul64(d2, x0).mulAdd(d1, x1).mulAdd(d0, x2)
	c1 = mul64(d3, x0).mulAdd(d2, x1).mulAdd(d1, x2)
	c2 = mul64(d4, x0).mulAdd(d3, x1).mulAdd(d2, x2)
	return c0, c1, c2, a
}

// mul sets z = a·b, of weight 1, for weights up to 7, in 54 word products (chapter 9).
// The matrix has the diagonals d(l) = a[l] for l ≥ 0 and 2·a[9+l] below; T(k) is its block around
// d(3k). The vector x is b plus 2p, written so that its thirds X0 ≥ X1 ≥ X2 step down limb by limb.
func (z *element521) mul(a, b *element521) {
	x := element521{
		b[0] + (17<<58 - 2), b[1] + 17*mask58, b[2] + 17*mask58,
		b[3] + (9<<58 - 17), b[4] + 9*mask58, b[5] + 9*mask58,
		b[6] + (1<<58 - 9), b[7] + mask58, b[8] + mask58}
	w0, w1, w2 := a[0]+a[3]+a[6], a[1]+a[4]+a[7], a[2]+a[5]+a[8]
	s6, s7, s8, a := block(a, w1+a[7], w2+a[8], w0, w1, w2, x[0], x[1], x[2])                          // (T(0) + T(1) + T(2))·X0
	s3, s4, s5, a := block(a, w1+a[7]+a[4], w2+a[8]+a[5], w0+a[6], w1+a[7], w2+a[8], x[3], x[4], x[5]) // (T(−1) + T(0) + T(1))·X1
	s0, s1, s2, a := block(a, 2*w1, 2*w2, w0+a[6]+a[3], w1+a[7]+a[4], w2+a[8]+a[5], x[6], x[7], x[8])  // (T(−2) + T(−1) + T(0))·X2
	p0, p1, p2, a := block(a, 2*a[4], 2*a[5], 2*a[6], 2*a[7], 2*a[8], x[3]-x[6], x[4]-x[7], x[5]-x[8]) // T(−1)·(X1 − X2)
	q0, q1, q2, a := block(a, 2*a[7], 2*a[8], a[0], a[1], a[2], x[0]-x[6], x[1]-x[7], x[2]-x[8])       // T(0)·(X0 − X2)
	r0, r1, r2, _ := block(a, a[1], a[2], a[3], a[4], a[5], x[0]-x[3], x[1]-x[4], x[2]-x[5])           // T(1)·(X0 − X1)
	c := s0.add(p0).add(q0)
	z[0], c = c.lo&mask58, s1.add(p1).add(q1).add(c.high())
	z[1], c = c.lo&mask58, s2.add(p2).add(q2).add(c.high())
	z[2], c = c.lo&mask58, s3.add(r0).sub(p0).add(c.high())
	z[3], c = c.lo&mask58, s4.add(r1).sub(p1).add(c.high())
	z[4], c = c.lo&mask58, s5.add(r2).sub(p2).add(c.high())
	z[5], c = c.lo&mask58, s6.sub(r0).sub(q0).add(c.high())
	z[6], c = c.lo&mask58, s7.sub(r1).sub(q1).add(c.high())
	z[7], c = c.lo&mask58, s8.sub(r2).sub(q2).add(c.high())
	// What lies above bit 521 is below 2^71 and returns to limbs 0 and 1.
	z[8], c = c.lo&(mask58>>1), uint128{c.hi >> 57, c.hi<<7 | c.lo>>57}.add(uint128{0, z[0]})
	z[0], z[1] = c.lo&mask58, z[1]+c.high().lo
}

// dot5 hands z back, like fold384.
func dot5(z *element521, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4 uint64) (uint128, *element521) {
	return mul64(a0, b0).mulAdd(a1, b1).mulAdd(a2, b2).mulAdd(a3, b3).mulAdd(a4, b4), z
}

// sqr sets z = a², of weight 1, for weights up to 7, in 45 word products.
func (z *element521) sqr(a *element521) {
	a0, a1, a2, a3, a4, a5, a6, a7, a8 := a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]
	var d uint128
	c, z := dot5(z, a0, a0, a1, 4*a8, a2, 4*a7, a3, 4*a6, a4, 4*a5)
	d, z = dot5(z, a0, 2*a1, a2, 4*a8, a3, 4*a7, a4, 4*a6, a5, 2*a5)
	z[0], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a2, a1, a1, a3, 4*a8, a4, 4*a7, a5, 4*a6)
	z[1], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a3, a1, 2*a2, a4, 4*a8, a5, 4*a7, a6, 2*a6)
	z[2], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a4, a1, 2*a3, a2, a2, a5, 4*a8, a6, 4*a7)
	z[3], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a5, a1, 2*a4, a2, 2*a3, a6, 4*a8, a7, 2*a7)
	z[4], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a6, a1, 2*a5, a2, 2*a4, a3, a3, a7, 4*a8)
	z[5], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a7, a1, 2*a6, a2, 2*a5, a3, 2*a4, a8, 2*a8)
	z[6], c = c.lo&mask58, d.add(c.high())
	d, z = dot5(z, a0, 2*a8, a1, 2*a7, a2, 2*a6, a3, 2*a5, a4, a4)
	z[7], c = c.lo&mask58, d.add(c.high())
	z[8], c = c.lo&(mask58>>1), uint128{c.hi >> 57, c.hi<<7 | c.lo>>57}.add(uint128{0, z[0]})
	z[0], z[1] = c.lo&mask58, z[1]+c.high().lo
}

// add sets z = x + y. The weights add up.
func (z *element521) add(x, y *element521) {
	z[0], z[1], z[2] = x[0]+y[0], x[1]+y[1], x[2]+y[2]
	z[3], z[4], z[5] = x[3]+y[3], x[4]+y[4], x[5]+y[5]
	z[6], z[7], z[8] = x[6]+y[6], x[7]+y[7], x[8]+y[8]
}

// sub sets z = x + 8p − y, of weight 1, for weights up to 7.
func (z *element521) sub(x, y *element521) {
	const m = 8 * mask58
	t0, t1, t2 := x[0]+m-y[0], x[1]+m-y[1], x[2]+m-y[2]
	t3, t4, t5 := x[3]+m-y[3], x[4]+m-y[4], x[5]+m-y[5]
	t6, t7, t8 := x[6]+m-y[6], x[7]+m-y[7], x[8]+8*(mask58>>1)-y[8]
	z[0], z[1], z[2] = t0&mask58+t8>>57, t1&mask58+t0>>58, t2&mask58+t1>>58
	z[3], z[4], z[5] = t3&mask58+t2>>58, t4&mask58+t3>>58, t5&mask58+t4>>58
	z[6], z[7], z[8] = t6&mask58+t5>>58, t7&mask58+t6>>58, t8&(mask58>>1)+t7>>58
}

// negate sets z to p − z if mask is all ones, for limbs within their widths.
func (z *element521) negate(mask uint64) {
	for j := range 8 {
		z[j] ^= mask & mask58
	}
	z[8] ^= mask & (mask58 >> 1)
}

// ripple adds c to z, carries from limb to limb and returns what lies above bit 521.
func (z *element521) ripple(c uint64) uint64 {
	for i := range 8 {
		z[i], c = (z[i]+c)&mask58, (z[i]+c)>>58
	}
	z[8], c = (z[8]+c)&(mask58>>1), (z[8]+c)>>57
	return c
}

// canonical returns the limbs of the residue below p, for weights up to 7. A first pass leaves r < 2^521 and a carry
// c < 16, with x ≡ r + c. If r + c + 1 reaches 2^521, the residue is r + c − p, and else r + c.
func (x *element521) canonical() element521 {
	z := *x
	c := z.ripple(0)
	over := z
	z.ripple(c + over.ripple(c+1))
	return z
}

func (z *element521) setWords(w *words) {
	for j := range z {
		z[j] = (w[58*j/64]>>(58*j%64) | w[58*j/64+1]<<1<<(63-58*j%64)) & mask58
	}
}

func (x *element521) words() (w words) {
	c := x.canonical()
	for j := range 8 { // whole words, as in setLimbs
		w[j] = c[j]>>(6*j) | c[j+1]<<(58-6*j)
	}
	w[8] = c[8] >> 48
	return w
}

// put writes the canonical limbs of x to t, step words apart.
func (x *element521) put(t []uint64, step int) {
	for j, limb := range x.canonical() {
		t[step*j] = limb
	}
}

// pick sets x and y to the entry digit>>1 of t, negated if digit is odd.
func (x *element521) pick(y *element521, t []uint64, digit uint16) {
	e := t[18*int(digit>>1):]
	*x, *y = element521(e[:9]), element521(e[9:18])
	y.negate(-uint64(digit & 1))
}

// scan sets z to entry number index of t, and reads all of t. The entries lie in groups of four: limb j of entry i
// of a group is its word 4j + i.
func (z *element521) scan(t []uint64, index uint64) {
	*z = element521{}
	for ; len(t) >= 36; t, index = t[36:], index-4 {
		_, m0 := bits.Sub64(index, 1, 0) // 1 if index is 0
		_, m1 := bits.Sub64(index^1, 1, 0)
		_, m2 := bits.Sub64(index^2, 1, 0)
		_, m3 := bits.Sub64(index^3, 1, 0)
		group := (*[36]uint64)(t)
		for j := range z {
			z[j] |= group[4*j]&-m0 | group[4*j+1]&-m1 | group[4*j+2]&-m2 | group[4*j+3]&-m3
		}
	}
}

type field521 []element521

func newField521(capacity int) field { return make(field521, capacity) }

//go:noinline
func (f field521) mul(d, a, b vec) {
	if runtime.GOARCH == "arm64" && d.n < 0 {
		apart([256]uint64{})
	}
	for i := 0; i < d.n; i += b.n {
		for j := range b.n {
			f[d.at+i+j].mul(&f[a.at+i+j], &f[b.at+j])
		}
	}
}

//go:noinline
func (f field521) sqr(d, a vec) {
	if runtime.GOARCH == "arm64" && d.n < 0 {
		apart([256]uint64{})
	}
	z, x := f[d.at:][:d.n], f[a.at:][:d.n]
	for i := range z {
		z[i].sqr(&x[i])
	}
}

func (f field521) add(d, a, b vec) {
	z, x, y := f[d.at:][:d.n], f[a.at:][:d.n], f[b.at:][:d.n]
	for i := range z {
		z[i].add(&x[i], &y[i])
	}
}

func (f field521) sub(d, a, b vec) {
	z, x, y := f[d.at:][:d.n], f[a.at:][:d.n], f[b.at:][:d.n]
	for i := range z {
		z[i].sub(&x[i], &y[i])
	}
}

func (f field521) mov(d, a vec) {
	step := min(a.n-1, 1)
	for i := range d.n {
		f[d.at+i] = f[a.at+i*step]
	}
}

func (f field521) set(i int, w words) { f[i].setWords(&w) }
func (f field521) clear()             { clear(f) }

//go:noinline
func (f field521) get(i int) words {
	if runtime.GOARCH == "arm64" && i < 0 {
		apart([256]uint64{})
	}
	return f[i].words()
}

// table lays public entries out one after the other, and secret ones as all x, then all y, each as scan reads them.
func (f field521) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	half := (x.n + 3) / 4 * 36
	if t == nil {
		t = make([]uint64, 2*half)
	}
	for from, at := range order {
		i := int(at)
		if secret {
			f[x.at+from].put(t[i/4*36+i%4:], 4)
			f[y.at+from].put(t[half+i/4*36+i%4:], 4)
		} else {
			f[x.at+from].put(t[18*i:], 1)
			f[y.at+from].put(t[18*i+9:], 1)
		}
	}
	return t
}

func (f field521) pick(x, y vec, t []uint64, digits []uint16) {
	for i, d := range digits {
		f[x.at+i].pick(&f[y.at+i], t, d)
	}
}

func (f field521) scan(x, y vec, t []uint64, digits []uint16) {
	for i, d := range digits {
		f[x.at+i].scan(t[:len(t)/2], uint64(d&(mark-1)>>1))
		f[y.at+i].scan(t[len(t)/2:], uint64(d&(mark-1)>>1))
	}
	f.negate(y, digits)
}

// negate negates y[i] if digits[i] is odd.
func (f field521) negate(y vec, digits []uint16) {
	for i, d := range digits {
		f[y.at+i].negate(-uint64(d & 1))
	}
}
