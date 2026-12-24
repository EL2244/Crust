package main

import (
	"fmt"
	"math/big"
)

// Products of pairs without SVE2. NEON multiplies 32 bits by 32, so each limb is cut in two, and a register holds the low
// halves of two elements and then their high halves. Column i of a product weighs the i-th power of half a limb.

func (s *stream) vector(text string, inout bool, in ...*value) *value {
	return s.emit("", text, inout, in...)
}

func (x *value) halved(low, high form) *value {
	x.form, x.top = low, high
	return x
}

// cutAt returns the forms of the halves of x, with the low one in [least, least + 2^n).
func (x *value) cutAt(n int, least int64) (low, high form) {
	return x.form.cut(func() span { return between(least, least+1<<n-1) }),
		x.form.cut(func() span { return x.form.fits(32+n, "half").plus(between(-least, -least)).over(n) })
}

func (s *stream) add32(x, y *value) *value {
	return s.vector("VADD V%[3]d.S4, V%[2]d.S4, V%[1]d.S4", false, x, y).halved(x.form.plus(power(0), y.form), x.top.plus(power(0), y.top))
}
func (s *stream) sub32(x, y *value) *value {
	minus := big.NewRat(-1, 1)
	return s.vector("VSUB V%[3]d.S4, V%[2]d.S4, V%[1]d.S4", false, x, y).halved(x.form.plus(minus, y.form), x.top.plus(minus, y.top))
}

// halves cuts at bit n. The low halves are not negative. The mask cuts them to n bits and keeps the high ones.
func (s *stream) halves(x []*value, n int) (cut []*value) {
	s.note("halves of limbs")
	mask := s.vector(fmt.Sprintf("VMOVQ $%#x, $-1, V%%[1]d", (1<<n-1)*(1<<32+1)), false)
	for _, x := range x {
		low := s.vector("XTN(%[2]d, %[1]d)", false, x)
		cut = append(cut, s.and(s.vector(fmt.Sprintf("SHRN2(%d, %%[3]d, %%[1]d)", n), true, low, x), mask).halved(x.cutAt(n, 0)))
	}
	return cut
}

// centred cuts at bit n. The low halves have a sign, and RSHRN2 rounds the high ones to match. (README.md, Secrets, has
// its standing under DIT.)
func (s *stream) centred(x []*value, n int) (cut []*value) {
	s.note("halves of limbs, centred")
	for _, x := range x {
		low := s.vector("XTN(%[2]d, %[1]d)", false, x)
		low = s.vector(fmt.Sprintf("VSHL $%d, V%%[2]d.S2, V%%[1]d.S2", 32-n), false, low)
		low = s.vector(fmt.Sprintf("SSHR2S(%d, %%[2]d, %%[1]d)", 32-n), false, low)
		cut = append(cut, s.vector(fmt.Sprintf("RSHRN2(%d, %%[3]d, %%[1]d)", n), true, low, x).halved(x.cutAt(n, -1<<(n-1))))
	}
	return cut
}

func (s *stream) swapped(x *value) *value {
	return s.vector("VEXT $8, V%[2]d.B16, V%[2]d.B16, V%[1]d.B16", false, x).halved(x.top, x.form)
}

// times returns sum + x·y for the low halves, or the high ones if half is "2".
func (s *stream) times(half string, sum, x, y *value) *value {
	f, g := x.form, y.form
	if half == "2" {
		f, g = x.top, y.top
	}
	f.fits(32, "half")
	g.fits(32, "half")
	product := form{}.add(power(0), f, g)
	if sum == nil {
		return s.vector("SMULL"+half+"(%[3]d, %[2]d, %[1]d)", false, x, y).is(product)
	}
	return s.vector("SMLAL"+half+"(%[4]d, %[3]d, %[1]d)", true, sum, x, y).is(sum.form.plus(power(0), product))
}

// row adds x·y[i] to the columns from 2i on: low by low, high by low, high by high, low by high.
func (s *stream) row(c []*value, x *value, y []*value) {
	turned := s.swapped(x)
	for _, pass := range []struct {
		half string
		at   int
		x    *value
	}{{"", 0, x}, {"", 1, turned}, {"2", 2, x}, {"2", 1, turned}} {
		for i := range y {
			c[2*i+pass.at] = s.times(pass.half, c[2*i+pass.at], pass.x, y[i])
		}
	}
}

func (s *stream) sum(x, y *value) *value {
	if x == nil {
		return y
	}
	return s.add(x, y)
}

// joined returns even + (odd modulo 2^n)·2^n + ⌊below/2^n⌋. Two shifts cut odd and move it.
func (s *stream) joined(even, odd, below *value, n int) *value {
	if odd != nil {
		part := odd.form.cut(func() span { return between(0, (1<<n-1)<<n) })
		even = s.vector(fmt.Sprintf("VUSRA $%d, V%%[3]d.D2, V%%[1]d.D2", 64-2*n), true, even, s.shl(odd, 64-n)).is(even.form.plus(power(0), part))
	}
	if below != nil {
		even = s.addSar(even, below, n)
	}
	return even
}

// halves521 is mul521, with the light factor on the diagonals. Its halves are centred, so that sums of three diagonals,
// some doubled, fit 32 bits. A block has seven columns, and the last is the first of the next third.
func (s *stream) halves521(heavy, light, addend []*value) []*value {
	a, b := s.centred(light, 29), s.halves(heavy, 29)
	twice := map[int]*value{}
	diagonal := func(l int) *value {
		if l >= 0 {
			return a[l]
		} else if twice[l] == nil {
			twice[l] = s.add32(a[l+9], a[l+9])
		}
		return twice[l]
	}
	three := func(l int) *value {
		if l < 0 {
			sum := s.add32(s.add32(a[l+9], a[l+6]), a[l+3])
			return s.add32(sum, sum)
		}
		return s.add32(s.add32(a[l], diagonal(l-3)), diagonal(l-6))
	}
	block := func(name string, c []*value, d func(int) *value, at int, x func(j int) *value) []*value {
		var diagonals [5]*value
		s.note("%s", name)
		for j := range 3 {
			v := x(j)
			for i := range 3 {
				if diagonals[2+i-j] == nil {
					diagonals[2+i-j] = d(at + i - j)
				}
			}
			s.row(c, v, diagonals[2-j:5-j])
		}
		return c
	}
	third := func(k int) func(int) *value { return func(j int) *value { return b[3*k+j] } }
	less := func(k, l int) func(int) *value { return func(j int) *value { return s.sub32(b[3*k+j], b[3*l+j]) } }
	minus := func(x, y []*value) (z []*value) {
		for i := range x {
			z = append(z, s.sub(x[i], y[i]))
		}
		return z
	}
	A := block("A", make([]*value, 7), diagonal, -3, less(1, 2))
	B := block("B", make([]*value, 7), diagonal, 0, less(2, 0))
	C := block("C", make([]*value, 7), diagonal, 3, less(0, 1))
	s.note("A − B, C − A, B − C")
	c0, c1, c2 := minus(A, B), minus(C, A), minus(B, C)
	c0 = block("three blocks times X2", c0, three, 0, third(2))
	c1[0] = s.add(c1[0], c0[6])
	c1 = block("three blocks times X1", c1, three, 3, third(1))
	c2[0] = s.add(c2[0], c1[6])
	c2 = block("three blocks times X0", c2, three, 6, third(0))
	return s.close521halves(append(append(c0[:6:6], c1[:6]...), c2...), addend)
}

// close521halves makes limbs of 19 columns.
func (s *stream) close521halves(c, addend []*value) []*value {
	s.note("limbs")
	top := s.addSar(c[18], c[17], 29) // weighs 2^522 ≡ 2
	e := make([]*value, 9)
	for k := range e {
		if k == 0 {
			e[k] = s.joined(s.add(s.add(c[0], top), top), c[1], nil, 29)
		} else {
			e[k] = s.joined(c[2*k], c[2*k+1], c[2*k-1], 29)
		}
		e[k] = s.add(e[k], addend[k])
	}
	return s.carry521(0)(e)
}

// karatsuba is columns384 on halves. n and h count halves here too, of which a limb has two.
func (s *stream) karatsuba(part string, start, a, b []*value, depth int) []*value {
	n, h := 2*len(a), len(a)
	c := append(start[:len(start):len(start)], make([]*value, 2*n-1-len(start))...)
	if depth == 0 {
		s.note("%s, %d limbs by %[2]d", part, h)
		for i := range a {
			s.row(c[2*i:], a[i], b)
		}
		return c
	}
	r := s.karatsuba("R"+part, nil, a[h/2:], b[h/2:], depth-1)
	p := s.karatsuba("P"+part, append(make([]*value, h), r[:h-1]...), a[:h/2], b[:h/2], depth-1)
	v := append(p[h:n-1:n-1], r[h-1])
	var middle, da, db []*value
	s.note("sums and differences for M%s", part)
	for j, x := range append(p[:h:h], r[h:]...) {
		middle = append(middle, s.sum(c[h+j], s.add(v[j%h], x)))
	}
	for j := range h {
		c[j] = s.sum(c[j], p[j])
		c[n+h-1+j] = s.sum(c[n+h-1+j], append(v[h-1:h:h], r[h:]...)[j])
	}
	for j := range h / 2 {
		da, db = append(da, s.sub32(a[j], a[h/2+j])), append(db, s.sub32(b[h/2+j], b[j]))
	}
	copy(c[h:], s.karatsuba("M"+part, middle, da, db, depth-1))
	return c
}

func (s *stream) halves384(heavy, light, addend []*value) []*value {
	return s.close384halves(s.karatsuba("", nil, s.halves(heavy, 24), s.halves(light, 24), 1), addend)
}

func (s *stream) close384halves(h, addend []*value) []*value {
	h = append(h, nil)
	s.note("columns from those of halves")
	c := make([]*value, 16)
	for k := 15; k > 0; k-- {
		c[k] = s.joined(h[2*k], h[2*k+1], h[2*k-1], 24)
	}
	c[0] = s.joined(h[0], h[1], nil, 24)
	return s.fold384(c, addend)
}
