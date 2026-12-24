package main

// Products of neon384 in general registers, on pieces of 24 bits: Neoverse N1 takes one cycle for such a term.

// squareLimbs384 hands out the 31 columns of a², from the top.
func (s *side) squareLimbs384(a []*planned) factor {
	return func(k int) *planned {
		var sum *planned
		for i := max(0, k-15); 2*i < k; i++ {
			sum = s.more(sum, a[i], a[k-i])
		}
		if sum != nil {
			sum = s.add(sum, sum)
		}
		if k%2 == 0 {
			sum = s.more(sum, a[k/2], a[k/2])
		}
		return sum.called("column %d", k)
	}
}

// productLimbs384 cuts once at y = x^8: with L = a0·b0, H = a1·b1 and M = (a0 − a1)·(b0 − b1) the product is
// L + y·(L + H − M) + y²·H. For U = L' + H, with L' the columns of L from 8 on, the columns from 8 on are U + L − M, and
// those from 16 on U + H' − M'. half(e, h) loads half h of factor e.
func (s *side) productLimbs384(load func(e, h int) []*planned) factor {
	var of [2][16]extent
	half := func(e, h int) []*planned {
		x := load(e, h)
		for i := range 8 {
			of[e][8*h+i] = x[i].extent
		}
		return x
	}
	block := func(name, op string, a, b []*planned, start func(k int) *planned) (sums []*planned) {
		s.note(name)
		for k := range 16 {
			sum := start(k)
			for i := max(0, k-7); i <= min(k, 7); i++ {
				if sum == nil {
					sum = s.op(pipeMadd, false, extent{}, "smull x@, w@, w@", a[i], b[k-i])
				} else {
					sum = s.op(pipeMadd, false, extent{}, op+" x@, w@, w@, x@", a[i], b[k-i], sum)
				}
			}
			sums = append(sums, sum)
		}
		return sums
	}
	defer s.resume()
	H := s.park(block("H", "smaddl", half(0, 1), half(1, 1), func(int) *planned { return nil })[:15]...)
	LU := s.park(block("L, U", "smaddl", half(0, 0), half(1, 0), func(k int) *planned {
		if k < 8 {
			return nil
		}
		return H(k - 8)
	})...)
	difference := func(e int) (d []*planned) {
		lo, hi := half(e, 0), half(e, 1)
		for i := range 8 {
			d = append(d, s.sub(lo[i], hi[i]))
		}
		return d
	}
	M := s.park(block("M", "smsubl", difference(0), difference(1), func(k int) *planned {
		if k < 8 {
			return s.add(LU(k), LU(k+8))
		} else if k < 15 {
			return s.add(LU(k), H(k))
		}
		return LU(k)
	})...)
	return func(k int) *planned {
		x := []factor{LU, M, M, H}[k/8](k - []int{0, 8, 8, 16}[k/8])
		x.extent = between(0, 0) // argued: the blocks sum to the plain column
		for i := max(0, k-15); i <= min(k, 15); i++ {
			x.extent = x.plus(of[0][i].times(of[1][k-i]))
		}
		return x
	}
}

// pieces384 is a·b in general registers for limbs of 48 bits, each cut into two pieces as in pairs384.go.
func (s *side) pieces384(a, b factor, square bool) []*planned {
	half := func(e, h int) (x []*planned) {
		for i := 4 * h; i < 4*h+4; i++ {
			limb := []factor{a, b}[e](i)
			x = append(x, s.op(pipeWord, false, between(0, 1<<24-1), "and x@, x@, #0xffffff", limb),
				s.op(pipeWord, false, limb.down(24).within(between(-1<<30, 1<<30-1)), "asr x@, x@, #24", limb))
		}
		return x
	}
	var column factor
	if square {
		column = s.squareLimbs384(append(half(0, 0), half(0, 1)...))
	} else {
		column = s.productLimbs384(half)
	}
	w := make([]*planned, 16)
	var even *planned
	for k := 15; k >= 0; k-- { // word k + 1 waits for the carry of column 2k + 1
		if k < 15 {
			odd := column(2*k + 1)
			w[k+1] = s.add(even, s.op(pipeWord, false, odd.down(24), "asr x@, x@, #24", odd))
			even = s.add(column(2*k), s.op(pipeWord, false, between(0, 1<<48-1<<24), "ubfiz x@, x@, #24, #24", odd))
		} else {
			even = column(30)
		}
	}
	w[0] = even
	return s.fold384(w)
}
