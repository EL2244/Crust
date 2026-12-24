package main

import (
	"fmt"
	"strings"
)

// Two products of P-384 side by side in NEON, on the limbs of sve384.go. Each limb is cut into its low 24 bits and the
// rest, so a factor has sixteen pieces at the powers of u = 2^24. Register i < 8 holds the pieces i and i + 8 of both
// elements. smlal multiplies the low halves of two registers and smlal2 the high halves.

// pairs384 serves TWICE of words384.
var pairs384 = func() sveField {
	field := sve384
	field.name, field.neon = "384p", true
	field.paces[2] = pace{7, 4, 48, 48, 1, 4}
	return field
}()

// neon384 is the same for cores whose products of words are slow, such as Neoverse N1: the general registers multiply
// pieces too (limbs384.go).
var neon384 = func() sveField {
	field := pairs384
	field.name, field.small = "384", true
	return field
}()

// pipePieces is pipeLimbs with more sums in turn, which Neoverse V1 needs to start two products a cycle.
var pipePieces = pipe{"limbs", 2, 4, 3, "vector ports"}

// four writes an instruction on pieces of 32 bits.
func (s *side) four(kind pipe, r extent, text string, in ...*planned) *planned {
	return s.op(kind, true, r.within(between(-1<<31, 1<<31-1)), text, in...)
}

// pieces cuts a factor, and returns the extent of each piece too.
func (s *side) pieces(a factor) (x []*planned, r [16]extent) {
	mask := s.constant(-24, func(extent) *planned {
		all := s.op(pipeVector, true, between(-1, -1), "movi v@.2d, #0xffffffffffffffff")
		return s.op(pipeShift, true, between(1<<24-1, 1<<24-1), "ushr v@.4s, v@.4s, #8", all).called("mask24")
	})
	for k := range 4 {
		lo, hi := a(k), a(k+4)
		r[2*k], r[2*k+8] = between(0, 1<<24-1), between(0, 1<<24-1)
		r[2*k+1], r[2*k+9] = r[2*k], r[2*k]
		if lo.lo != nil {
			r[2*k+1], r[2*k+9] = lo.down(24), hi.down(24)
		}
		low := s.op(pipeVector, true, extent{}, "uzp1 v@.4s, v@.4s, v@.4s", lo, hi)
		rest := s.four(pipeShift, r[2*k+1], "shrn v@.2s, v@.2d, #24", lo)
		rest = s.change(pipeShift, r[2*k+1].or(r[2*k+9]).within(between(-1<<31, 1<<31-1)), "shrn2 v@.4s, v@.2d, #24", rest, hi)
		if lo.lo == nil { // limbs of whole words (four384.go)
			rest = s.four(pipeVector, r[2*k], "and v@.16b, v@.16b, v@.16b", rest, mask)
		}
		x = append(x, s.four(pipeVector, r[2*k], "and v@.16b, v@.16b, v@.16b", low, mask), rest)
	}
	return x, r
}

// mla adds or subtracts the product of the low halves or the high halves. Sums count modulo 2^64.
func (s *side) mla(c *planned, minus bool, high int, x, y *planned) *planned {
	form := []string{" v@.2d, v@.2s, v@.2s", "2 v@.2d, v@.4s, v@.4s"}[high]
	if c == nil {
		require(!minus, "a column begins with a sum")
		return s.op(pipePieces, true, extent{}, "smull"+form, x, y)
	}
	return s.change(pipePieces, extent{}, []string{"smlal", "smlsl"}[oneIf(minus)]+form, c, x, y)
}

// pairs384 cuts once (Karatsuba). With P, Q and M the columns of the low halves, the high halves and the differences
// (aL − aH)·(bH − bL), and U[j] = P[8+j] + Q[j], the columns are P[j], U[j] + P[j] + M[j], U[j] + Q[8+j] + M[8+j] and Q[8+j].
func (s *side) pairs384(a, b factor, square bool) []*planned {
	return s.fold384(s.pairWords384(a, b, square))
}

// pairWords384 gives the sixteen words before the fold.
func (s *side) pairWords384(a, b factor, square bool) []*planned {
	s.note("pieces of 24 bits")
	x, rx := s.pieces(a)
	y, ry := x, rx
	twice := func(v []*planned) (w []*planned) {
		for _, p := range v {
			w = append(w, s.four(pipeVector, p.up(1), "add v@.4s, v@.4s, v@.4s", p, p))
		}
		return w
	}
	if !square {
		y, ry = s.pieces(b)
	}
	// differences has those of the pieces i and i + 4 in register i.
	differences := func(v []*planned, first int) (d []*planned) {
		for i := range 4 {
			lo, hi := s.zip(first, v[i], v[i+4]), s.zip(1-first, v[i], v[i+4])
			d = append(d, s.four(pipeVector, lo.plus(hi.negated()), "sub v@.4s, v@.4s, v@.4s", lo, hi))
		}
		return d
	}
	var parked factor
	if !square {
		parked = s.park(append(differences(x, 0), differences(y, 1)...)...)
	}
	// block adds the column k of x·y for n pieces each, or of x² with y = 2x.
	block := func(c *planned, minus bool, high, k, n int, x, y []*planned) *planned {
		for i := max(0, k-n+1); i <= min(k, n-1); i++ {
			if j := k - i; !square || i < j {
				c = s.mla(c, minus, high, x[i], y[j])
			} else if i == j {
				c = s.mla(c, minus, high, x[i], x[i])
			}
		}
		return c
	}
	column := func(k int) extent {
		r := between(0, 0)
		for i := max(0, k-15); i <= min(k, 15); i++ {
			r = r.plus(rx[i].times(ry[k-i]))
		}
		return r.fits()
	}
	// word joins the columns 2k and 2k + 1, cut at 48 bits, and what the odd column below has above its cut.
	c := make([]*planned, 32)
	cut := func(k int) *planned {
		low := s.op(pipeShift, true, extent{}, "shl v@.2d, v@.2d, #40", c[k])
		low.extent = extent{}
		return low
	}
	word := func(k int) *planned {
		w := c[2*k]
		w.extent = column(2 * k)
		if k < 15 {
			w = s.change(pipeShiftAdd, w.plus(between(0, 1<<48-1)).fits(), "usra v@.2d, v@.2d, #16", w, cut(2*k+1))
		}
		if k > 0 {
			c[2*k-1].extent = column(2*k - 1)
			w = s.addDown(w, c[2*k-1], 24)
		}
		return w.called("word %d", k)
	}
	w := make([]*planned, 16)
	swap := func(v []*planned) (swapped []*planned) {
		for _, p := range v {
			swapped = append(swapped, s.op(pipeVector, true, p.extent, "ext v@.16b, v@.16b, v@.16b, #8", p, p))
		}
		return swapped
	}
	if square {
		s.note("columns")
		y = twice(x)
		z := swap(y)
		for k := 30; k >= 0; k-- {
			for i := max(0, k-15); i <= min(k-8, 7); i++ {
				c[k] = s.mla(c[k], false, 0, x[i], z[k-8-i])
			}
			c[k] = block(block(c[k], false, 1, k-16, 8, x, y), false, 0, k, 8, x, y)
			if k%2 == 1 {
				w[k/2+1] = word(k/2 + 1)
			}
		}
		w[0] = word(0)
		return w
	}
	s.note("Q and P from column 8 on")
	for j := 6; j >= 0; j-- {
		c[24+j] = block(nil, false, 1, 8+j, 8, x, y)
		if j%2 == 1 {
			w[j/2+13] = word(j/2 + 13)
		}
	}
	q := s.park(append(c[24:31:31], w[13:]...)...)
	for j := 6; j >= 0; j-- {
		c[16+j] = block(nil, false, 0, 8+j, 8, x, y)
	}
	s.note("Q and P below column 8")
	for j := 7; j >= 0; j-- {
		c[j] = block(nil, false, 0, j, 8, x, y)
		u := block(c[16+j], false, 1, j, 8, x, y)
		c[8+j], c[16+j] = s.add(u, c[j]), u
		if j < 7 {
			c[16+j] = s.add(u, q(j))
		}
		if j%2 == 1 && j < 7 {
			w[j/2+1] = word(j/2 + 1)
		}
	}
	w[0] = word(0)
	ends := s.park(w[0], w[1], w[2], w[3], c[7])
	s.note("M")
	var d, e []*planned
	for i := range 4 {
		d, e = append(d, parked(i)), append(e, parked(4+i))
	}
	swapped := swap(e)
	c[24], c[25] = q(0), q(1)
	for k := 23; k >= 8; k-- {
		m := k - 8
		v := block(block(c[k], false, 0, m, 4, d, e), false, 1, m-8, 4, d, e)
		for i := max(0, m-7); i <= min(m-4, 3); i++ {
			v = s.mla(s.mla(v, false, 0, d[i], swapped[m-4-i]), false, 1, d[i], swapped[m-4-i])
		}
		if c[k] = v; k%2 == 1 {
			w[k/2+1] = word(k/2 + 1)
		}
	}
	c[7] = ends(4)
	w[4] = word(4)
	for k := range 4 {
		w[k] = ends(k)
	}
	for k := 13; k < 16; k++ {
		w[k] = q(k - 6)
	}
	return w
}

// columns384 returns the sixteen words of a·b in general registers, by schoolbook, before the fold. In a square the high
// sums take the doubled terms from a factor moved up one bit more, and the low sums are doubled.
func (s *side) columns384(a, b factor, square bool) []*planned {
	var x, y [8]*planned
	var up [8]raised
	w := make([]*planned, 16)
	var above twoSums
	for k := 14; k >= 0; k-- {
		var c twoSums
		for i := max(0, k-7); i <= min(k, 7); i++ {
			j := k - i
			if x[i] == nil {
				x[i] = a(i)
			}
			if x[j] == nil && square {
				x[j] = a(j)
			} else if y[j] == nil && !square {
				y[j] = b(j)
			}
			if up[i].up == nil && (!square || i < j) {
				up[i] = s.raise(x[i], raise384+oneIf(square))
			}
			if !square {
				c = s.term(c, up[i], y[j])
			} else if i < j {
				c = s.term(c, up[i], x[j])
			}
		}
		if square && c.low != nil { // the sum counts twice
			c.scale, c.rest = c.scale+1, c.rest.up(1)
		}
		if square && k%2 == 0 {
			d := s.term(twoSums{}, s.raise(x[k/2], raise384), x[k/2])
			if c.low != nil {
				low := s.op(pipeWord, false, extent{}, "add x@, x@, x@, lsl #1", d.low, c.low)
				d = twoSums{low, s.add(d.high, c.high), d.rest.plus(c.rest), d.scale}
			}
			c = d
		} else if square {
			c.low = s.wrapUp(c.low, 1)
		}
		if k == 14 {
			w[15] = s.shl(c.high, c.scale-48)
		} else {
			w[k+1] = s.addUp(s.rest(above), c.high, c.scale-48)
		}
		above = c
	}
	w[0] = s.rest(above)
	return w
}

// stepPairs is STEP by stepInThrees, each round a call of the products of MUL.
func (field sveField) stepPairs(f *file) {
	const size, apart = 64, framePlaces + 24*4
	place := map[string]int{"me": 0, "ne": 1, "hh": 2, "N": 3, "r": 4, "h": 5, "H": 6, "Hhh": 7, "d": 8, "rr": 9, "E": 10, "rE": 11, "q": 12,
		"EE": 13, "j": 14, "z": 15, "e": 16, "X": 17, "w": 18, "b": 19, "K": 20, "jN": 21, "EEE": 22, "D": 23, "J": 24, "xz": 25}
	at := func(name string) int { // x0 points to d[12]
		return size * (placeOf(place, name) - 12)
	}
	columns := map[string]string{"x": "add %s, {a}, #0", "v": "sub %s, {a}, #64", "n": "add %s, x17, #0", "m": "add %s, x17, #64"}
	holds := map[string]extent{"x": field.loose, "v": field.loose, "n": field.loose, "m": field.loose}
	for _, name := range strings.Fields("z e X w b") {
		holds[name] = field.fresh
	}
	// sum sets to to the terms, each a name behind its sign, and carries if asked to.
	sum := func(to string, carry bool, first string, terms ...string) {
		f.note("%s = %s %s", to, first, strings.Join(terms, " "))
		get := func(r int, name string) {
			f.op("ldp q%d, q%d, [{d}, #%d] // %s", r, r+1, at(name), name)
			f.op("ldp q%d, q%d, [{d}, #%d]", r+2, r+3, at(name)+32)
		}
		get(0, first)
		r, last := holds[first], ""
		for _, term := range terms {
			if name := term[1:]; name != last {
				get(4, name)
				last = name
			}
			if term[0] == '-' {
				r = r.plus(holds[last].negated())
			} else {
				r = r.plus(holds[last])
			}
			for i := range 4 {
				f.op("%s %s, %[2]s, %s", map[byte]string{'+': "add", '-': "sub"}[term[0]], v2(i), v2(4+i))
			}
		}
		if holds[to] = r; carry {
			r.within(between(-1<<56, 1<<56)) // so the carry of limb 7, times z, is below 2^41
			carry48(f)
			holds[to] = field.fresh
		}
		f.op("stp q0, q1, [{d}, #%d]", at(to))
		f.op("stp q2, q3, [{d}, #%d]", at(to)+32)
	}
	// round takes d, a and b of each product. A place that stays open repeats the last.
	round := func(products ...string) {
		require(len(products) <= field.places(), "more products than places")
		f.note("%s", strings.Join(products, ", "))
		f.ops(fmt.Sprintf("ldr x17, [sp, #%d]", apart), "add x17, x17, {a}")
		for k := range field.places() {
			names := strings.Fields(products[min(k, len(products)-1)])
			for i, name := range names {
				if text, ok := columns[name]; ok {
					f.op(text+" // &%s", fmt.Sprint("x", 5+i), name)
				} else {
					f.op("%s x%d, {d}, #%d // &%s", []string{"add", "sub"}[oneIf(at(name) < 0)], 5+i, max(at(name), -at(name)), name)
				}
			}
			holds[names[1]].within(field.wide())
			holds[names[2]].within(field.loose)
			f.op("str x5, [sp, #%d]", framePlaces+24*k)
			f.op("stp x6, x7, [sp, #%d]", framePlaces+24*k+8)
		}
		for _, product := range products {
			holds[strings.Fields(product)[0]] = field.fresh
		}
		f.op("bl Lproducts%s", field.name)
	}
	unit(f, "field="+field.name, "STEP: fastp_step of formulas.c (stepPairs in gen/pairs384.go). x0 points to d[12], x1 runs along the columns x, and the frame has the",
		"distance to the columns n. A product is written as d a b.", field.format)
	f.let("size", size, "apart", apart)
	asm(f, `
	LSTEP{field}:
		add {d}, {d}, #12*{size}
		sub {b}, {b}, {a}
		str {b}, [sp, #{apart}]
		sub x5, {n}, #1
		add {a}, {a}, x5, lsl #6
	Lstep{field}:`)
	inCalls(stepInThrees, round, sum)
	f.ops("sub {a}, {a}, #{size}", "sub {n}, {n}, #1", "cbnz {n}, Lstep{field}", "b Lnext{field}")
}
