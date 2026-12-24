// Written by parts.py. Parts of the functions of the package, for the proofs. Statements speak of none of them.

package fastp

import (
	"math/bits"
	"runtime"
)

func (md *modulus) updateX(a, b *limbs, t matrix, inv uint64, z *[4]uint64, xs, ys uint64) {
	a0, b0 := a[0], b[0]
	j, k := uint64(t.u*a0+t.v*b0)*inv&mask60, uint64(t.q*a0+t.r*b0)*inv&mask60
	z[0], z[1] = j, k
	// To multiply without signs, add 2^60 to the entries and take a + b off the quotients.
	u, v, q, r := uint64(t.u+1<<60), uint64(t.v+1<<60), uint64(t.q+1<<60), uint64(t.r+1<<60)
	// In place, amd64 takes addresses in the first loop from reloaded words (b, md), against the rule for Zen (chapter 13).
	// On copies in the frame Go 1.27 does not; the loop's bound and the stores
	// after it still do. arm64 works in place, where it spills nothing; the compiler drops its unused copies.
	var p0, s0 limbs
	o0 := *a
	n0 := *b
	m0 := md.limbs
	o, n, p, s, m := a, b, a, b, &md.limbs // reads o, n and m, writes p and s
	if runtime.GOARCH != "arm64" {
		o, n, p, s, m = &o0, &n0, &p0, &s0, &m0
	}
	count := md.count
	var ac, bc int64 // carries
	var x, y uint64
	for i := range count {
		ac, bc = ac-int64(x+y), bc-int64(x+y)
		x, y = uint64(o[i]), uint64(n[i])
		ahi, alo := mulAcc(u, x, uint64(ac>>63), uint64(ac))
		ahi, alo = mulAcc(v, y, ahi, alo)
		bhi, blo := mulAcc(q, x, uint64(bc>>63), uint64(bc))
		bhi, blo = mulAcc(r, y, bhi, blo)
		if inv != 0 {
			ahi, alo = mulAcc(j, uint64(m[i]^veil), ahi, alo)
			bhi, blo = mulAcc(k, uint64(m[i]^veil), bhi, blo)
		}
		if i == 0 {
			z[2], z[3] = alo&mask60, blo&mask60
		}
		if i > 0 {
			p[i-1], s[i-1] = int64(alo&mask60), int64(blo&mask60)
		}
		ac, bc = int64(ahi<<4|alo>>60), int64(bhi<<4|blo>>60)
	}
	// The top limbs may be negative, and were read as 2^64 too large then.
	p[count-1] = (ac - int64(x+y+(xs&u+ys&v)<<4))
	s[count-1] = (bc - int64(x+y+(xs&q+ys&r)<<4))
	for i := count; i < len(p); i++ {
		p[i], s[i] = 0, 0
	}
	if runtime.GOARCH != "arm64" {
		*a = *p
		*b = *s
	}
}

func (md *modulus) pass(pf, pg, pd, pe *limbs, s *[1]int64) {
	f, g, d, e, t := *pf, *pg, *pd, *pe, s[0]
		var a, b matrix
		f0, g0 := f[0]^veil, g[0]^veil
		a, t = divsteps(f0, g0, t)
		if runtime.GOARCH == "arm64" { // read again: kept across the call, they would be spilled without the veil
			f0, g0 = f[0]^veil, g[0]^veil
		}
		b, t = divsteps((a.u*f0+a.v*g0)>>30, (a.q*f0+a.r*g0)>>30, t)
		a = matrix{b.u*a.u + b.v*a.q, b.u*a.v + b.v*a.r, b.q*a.u + b.r*a.q, b.q*a.v + b.r*a.r}
		md.update(&f, &g, a, 0)
		md.update(&d, &e, a, md.inv)
	*pf, *pg, *pd, *pe, s[0] = f, g, d, e, t
}

func leave(d *limbs) (z words) {
	_ = z // the check for nil, before w holds a secret (secrets.go)
	for i := range 8 {
		z[i] = uint64(d[i])>>(4*i) | uint64(d[i+1])<<(60-4*i)
	}
	z[8] = uint64(d[8]) >> 32
	return z
}

func (l *limbs) enter(w *words) {
	for i := range l {
		x := w[60*i/64] >> (60 * i % 64)
		x |= w[60*i/64+1] << 1 << (63 - 60*i%64)
		l[i] = int64(x&mask60)
	}
}

func (md *modulus) tail(pf, pd *limbs) words {
	f, d := *pf, *pd
	var e limbs
	e = md.limbs
	md.update(&d, &e, matrix{u: (1 - (f[0]^veil)&2) << 54, v: 1 << 59}, md.inv)
	for i := range d {
		d[i] ^= veil
	}
	z := leave(&d)
	return md.reduce(&z)
}

func (md *modulus) mulX(x, y *words) words {
	var room [10 + 16 + 9 + 16]uint64 // Granite Rapids' prefetcher finds zeros 16 words ahead of the loops over t and z
	t, z := (*[10]uint64)(room[:]), (*words)(room[26:])
	*z = *x
	m := md.m[:md.size]
	a, sum := z[:len(m)], t[:len(m)]
	for _, b := range y[:len(m)] {
		c, low := mulAdd(z[0], b, t[0], 0)
		q := low * md.inv
		d, _ := mulAdd(md.m[0], q, low, 0)
		for j := 1; j < len(m); j++ {
			c, low = mulAdd(a[j], b, sum[j], c)
			d, sum[j-1] = mulAdd(m[j], q, low, d)
		}
		high, over := bits.Add64(t[len(m)], c, 0)
		t[len(m)-1], c = bits.Add64(high, d, 0)
		t[len(m)] = over + c
	}
	return words(t[:9]) // t < 2m < 2^576
}

func exactX_p384m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { p384m.updateX(a, b, *t, 0, z, xs, ys) }
func modX_p384m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { p384m.updateX(a, b, *t, p384m.inv, z, xs, ys) }
func exactX_n384m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { n384m.updateX(a, b, *t, 0, z, xs, ys) }
func modX_n384m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { n384m.updateX(a, b, *t, n384m.inv, z, xs, ys) }
func exactX_p521m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { p521m.updateX(a, b, *t, 0, z, xs, ys) }
func modX_p521m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { p521m.updateX(a, b, *t, p521m.inv, z, xs, ys) }
func exactX_n521m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { n521m.updateX(a, b, *t, 0, z, xs, ys) }
func modX_n521m(a, b *limbs, t *matrix, z *[4]uint64, xs, ys uint64) { n521m.updateX(a, b, *t, n521m.inv, z, xs, ys) }
