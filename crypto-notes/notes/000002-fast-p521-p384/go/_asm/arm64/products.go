package main

// A column C of a product does not fit a word. It is summed twice (chapter 10): modulo 2^64, to low, and over 2^s with
// each term rounded, to high. Then C = 2^s·high + r, and r, a sum of rounding errors, fits a word: it is low − 2^s·high
// modulo 2^64. One factor is shifted left by n bits for the high product, which makes s = 63 − n on pairs and 64 − n on
// words.
type column struct{ low, high *value }

// A factor is a limb as it is and shifted left.
type factor column

func (s *stream) term(c column, x factor, y *value) column {
	return column{s.mulLow(c.low, x.low, y), s.mulHigh(c.high, x.high, y)}
}

func (s *stream) plus(c, d column) column {
	if c.low == nil {
		return d
	}
	return column{s.add(c.low, d.low), s.add(c.high, d.high)}
}

func (s *stream) minus(c, d column) column { return column{s.sub(c.low, d.low), s.sub(c.high, d.high)} }

// P-521. High sums count 2^60. The word that a limb is cut from has the errors of nine roundings, the column below and
// the addend, which limits the weights of the factors. The light one is moved up. ranges.go checks each round.

func (s *stream) up521(x *value) factor {
	if s.pair {
		return factor{x, s.shl(x, 3)}
	}
	return factor{x, s.shl(x, 4)}
}

// mul521 is the product of element521.mul on signed limbs, a heavy and b light: with T(k) the block around the diagonal
// 3k and the thirds X0, X1, X2 of b, A = T(−1)·(X1 − X2), B = T(0)·(X2 − X0) and C = T(1)·(X0 − X1), the thirds of the
// product are A − B, C − A and B − C plus the sums of three blocks times X2, X1 and X0.
func (s *stream) mul521(a, b, addend []*value) []*value {
	if s.pair && s.neon {
		return s.halves521(a, b, addend)
	}
	diagonal := func(l int) *value {
		if l < 0 {
			return s.add(a[l+9], a[l+9])
		}
		return a[l]
	}
	// three is the sum of the diagonals l, l − 3 and l − 6. From one to that three places lower, a[l + 3] gives way to 2·a[l + 3].
	sums := map[int]*value{}
	var three func(l int) *value
	three = func(l int) *value {
		if sums[l] == nil && l >= 6 {
			sums[l] = s.add(s.add(a[l], a[l-3]), a[l-6])
		} else if sums[l] == nil {
			sums[l] = s.add(three(l+3), a[l+3])
		}
		return sums[l]
	}
	// block adds to c the 3×3 block whose entry (i, j) is d(at + i − j), times the limbs x(j).
	block := func(name string, c []column, d func(int) *value, at int, x func(j int) *value) []column {
		var diagonals [5]*value
		s.note("%s", name)
		for j := 2; j >= 0; j-- {
			up := s.up521(x(j))
			for i := range 3 {
				if diagonals[2+i-j] == nil {
					diagonals[2+i-j] = d(at + i - j)
				}
				c[i] = s.term(c[i], up, diagonals[2+i-j])
			}
		}
		return c
	}
	third := func(k int) func(int) *value { return func(j int) *value { return b[3*k+j] } }
	less := func(k, l int) func(int) *value { return func(j int) *value { return s.sub(b[3*k+j], b[3*l+j]) } }
	minus := func(x, y []column) []column {
		return []column{s.minus(x[0], y[0]), s.minus(x[1], y[1]), s.minus(x[2], y[2])}
	}
	B := block("B", make([]column, 3), diagonal, 0, less(2, 0))
	A := block("A", make([]column, 3), diagonal, -3, less(1, 2))
	C := block("C", make([]column, 3), diagonal, 3, less(0, 1))
	s.note("A − B, C − A, B − C")
	c0, c1, c2 := minus(A, B), minus(C, A), minus(B, C)
	c, end := make([]column, 9), s.end521(addend)
	copy(c[6:], block("three blocks times X0", c2, three, 6, third(0)))
	end(c)
	copy(c, block("three blocks times X2", c0, three, 0, third(2)))
	end(c)
	copy(c[3:], block("three blocks times X1", c1, three, 3, third(1)))
	return end(c)
}

// sqr521 takes the products a[i]·a[j] for i ≤ j, three columns at a time. a[j] is doubled if i < j, and again if the
// product wraps round, since 2^522 ≡ 2.
func (s *stream) sqr521(a []*value) []*value {
	c, end := make([]column, 9), s.end521(make([]*value, 9))
	for _, from := range []int{6, 0, 3} {
		times := map[[2]int]*value{}
		s.note("columns %d to %d of a square", from, from+2)
		for i := range 9 {
			var up factor
			for k := from; k < from+3; k++ {
				if j := (k - i + 9) % 9; i <= j {
					if up.low == nil {
						up = s.up521(a[i])
					}
					key := [2]int{j, min(j-i, 1) + (i+j)/9}
					if key[1] == 0 {
						times[key] = a[j]
					} else if times[key] == nil {
						times[key] = s.shl(a[j], key[1])
					}
					c[k] = s.term(c[k], up, times[key])
				}
			}
		}
		end(c)
	}
	return end(c)
}

// end521 returns a function that makes limbs as soon as the columns that they need are there. It joins the sums of a
// column and the high sum of the one below, adds the addend, and carries. A high sum weighs 2^60 = 4·2^58, and 2^524 ≡ 8
// from the last column to the first.
func (s *stream) end521(addend []*value) func(c []column) []*value {
	down := uint64(0)
	if !s.pair {
		down = 3 // words round down: a column of mul521 has errors between −3·2^60 and 6·2^60, which this centres
	}
	e, carry := make([]*value, 9), s.carry521(down)
	return func(c []column) []*value {
		s.note("limbs")
		for k := range e {
			if below := c[(k+8)%9]; e[k] == nil && c[k].low != nil && below.low != nil {
				e[k] = s.addShl(s.subShl(s.add(c[k].low, addend[k]), c[k].high, 60), below.high, 2+(9-k)/9)
			}
		}
		return carry(e)
	}
}

// carry521 returns a function that cuts each word to the width of its limb, with a sign, and adds what is left of the
// one below, rounded, as far as the words are there. It first moves down·2^59 from each word to the one above. One
// constant has half a limb, for the rounding, less what the word gives up, plus what it gets from below.
func (s *stream) carry521(down uint64) func(e []*value) []*value {
	width := func(k int) int { return 58 - k/8 }
	constants := map[uint64]*value{}
	constant := func(x uint64) *value {
		if constants[x] == nil {
			constants[x] = s.constant(x)
		}
		return constants[x]
	}
	up, limbs := make([]*value, 9), make([]*value, 9)
	return func(e []*value) []*value {
		for k := range e {
			if up[k] == nil && e[k] != nil {
				up[k] = s.add(e[k], constant(1<<(width(k)-1)-down<<59+down<<(59-width((k+8)%9))))
			}
		}
		for k := range e {
			if below := (k + 8) % 9; limbs[k] == nil && up[k] != nil && up[below] != nil {
				cut := s.sub(s.and(up[k], constant(1<<width(k)-1)), constant(1<<(width(k)-1)))
				limbs[k] = s.addSar(cut, up[below], width(below))
			}
		}
		return limbs
	}
}

// carry384 is one step of carries on all limbs. What leaves the last weighs 2^384 ≡ (1 − 2^32) + (1 + 2^32)·2^96.
func (s *stream) carry384(e []*value) []*value {
	limbs, mask := make([]*value, 8), s.constant(1<<48-1)
	c := s.addSar(s.constant(0), e[7], 48)
	moved := s.shl(c, 32)
	for k := range e {
		limbs[k] = s.addSar(s.and(e[k], mask), e[(k+7)%8], 48)
	}
	limbs[0] = s.sub(limbs[0], moved)
	limbs[2] = s.add(limbs[2], s.add(c, moved))
	return limbs
}

// P-384. High sums count 2^51 on pairs and 2^52 on words. The light factor is moved up by 12 bits, so the differences of
// its limbs have to stay within 2^51.

// mul384 cuts twice where products are slow: on pairs in SVE2, and on words beside NEON, as on Neoverse N1.
func (s *stream) mul384(heavy, light, addend []*value) []*value {
	switch {
	case s.pair && s.neon:
		return s.halves384(heavy, light, addend)
	case s.pair || s.neon:
		return s.close384(s.columns384("", nil, light, heavy, 2), addend)
	}
	return s.close384(s.columns384("", nil, light, heavy, 1), addend)
}

// columns384 adds the columns of a·b to start, and cuts in halves depth times (Karatsuba): with P, R and M the columns
// of the low halves, the high halves and the differences, and V[j] = P[h + j] + R[j], they are
//
//	column j          P[j]
//	column h + j      V[j] + P[j] + M[j]
//	column n + j      V[j] + R[h + j] + M[h + j]
//	column n + h + j  R[h + j]
//
// P starts from R[j] at h + j, which makes V, and M from the other terms of its columns, so that products accumulate
// onto them. A half has n − 1 columns, so V[h − 1] is R[h − 1] alone, and it is column n + h − 1. part names the call,
// as MP for M within P.
func (s *stream) columns384(part string, start []column, a, b []*value, depth int) []column {
	n, h := len(a), len(a)/2
	c := append(start[:len(start):len(start)], make([]column, 2*n-1-len(start))...)
	if depth == 0 {
		s.note("%s, %d limbs by %[2]d", part, n)
		for i := range n {
			up := factor{a[i], s.shl(a[i], 12)}
			for j := range n {
				c[i+j] = s.term(c[i+j], up, b[j])
			}
		}
		return c
	}
	r := s.columns384("R"+part, nil, a[h:], b[h:], depth-1)
	p := s.columns384("P"+part, append(make([]column, h), r[:h-1]...), a[:h], b[:h], depth-1)
	v := append(p[h:n-1:n-1], r[h-1])
	var middle []column
	s.note("sums and differences for M%s", part)
	for j, x := range append(p[:h:h], r[h:]...) {
		middle = append(middle, s.plus(c[h+j], s.plus(v[j%h], x)))
	}
	da, db := make([]*value, h), make([]*value, h)
	for j := range h {
		c[j] = s.plus(c[j], p[j])
		c[n+h-1+j] = s.plus(c[n+h-1+j], append(v[h-1:h:h], r[h:]...)[j])
		da[j], db[j] = s.sub(a[j], a[h+j]), s.sub(b[h+j], b[j])
	}
	copy(c[h:], s.columns384("M"+part, middle, da, db, depth-1))
	return c
}

// close384 joins the sums, adds the addend, folds h[j] = c[8 + j] by x^8 ≡ 1 + x² + 2^32·(x² − 1) for x = 2^48, and
// carries in the same step (chapter 10).
func (s *stream) close384(columns []column, addend []*value) []*value {
	over := 52
	if s.pair {
		over = 51
	}
	c := make([]*value, 16)
	s.note("columns from their two sums")
	c[15] = s.shl(columns[14].high, over-48)
	for k := 14; k >= 0; k-- {
		if c[k] = s.subShl(columns[k].low, columns[k].high, over); k > 0 {
			c[k] = s.addShl(c[k], columns[k-1].high, over-48)
		}
	}
	return s.fold384(c, addend)
}

// fold384 takes sixteen words c[j] at x^j. Limb j is sum + 2^32·(h[j − 2] − h[j]), which does not fit a word: its low
// 32 bits are those of sum, and v has the rest, of which 16 bits stay and the others are carried. What leaves limb 7
// joins h[0], which limbs 2 and 0 read later.
func (s *stream) fold384(c, addend []*value) []*value {
	s.note("the fold")
	h, limbs, mask := c[8:], make([]*value, 8), s.constant(1<<48-1)
	for j := 7; j >= 6; j-- { // (1 + 2^32)·h[j]·x^(j + 2) lies at x^8 or above: back into h, cut at 48 bits
		h[j-5] = s.addSar(h[j-5], h[j], 16)
		h[j-6] = s.add(s.add(h[j-6], h[j]), s.and(s.shl(h[j], 32), mask))
	}
	for j := 7; j >= 0; j-- {
		sum, v := s.add(s.add(c[j], addend[j]), h[j]), (*value)(nil)
		if j >= 2 {
			sum = s.add(sum, h[j-2])
			v = s.addSar(s.sub(h[j-2], h[j]), sum, 32)
		} else {
			v = s.addSar(s.sub(s.constant(0), h[j]), sum, 32)
		}
		if limbs[j] = s.and(s.join32(sum, v), mask); j == 7 {
			h[0] = s.addSar(h[0], v, 16)
		} else {
			limbs[j+1] = s.addSar(limbs[j+1], v, 16)
		}
	}
	return limbs
}
