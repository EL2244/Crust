package main

import (
	"fmt"
	"strings"
)

// P-384 in SVE2 has eight limbs at the bits 48i. Carries move a limb out of [0, 2^48) by far less than 2^44, and SCAN
// negates limbs. loose is the range up to which the tests fill limbs; twice it leaves carries in [−3, 2].
var sve384 = sveField{name: "384s", limbs: 8, loose: between(-5<<46, 5<<46), fresh: between(-1<<44, 17<<44),
	paces:   [4]pace{{6, 4, 24, 24, 3, 4}, {6, 4, 16, 16, 3, 2}, {8, 3, 32, 32, 3, 4}, {7, 4, 24, 24, 1, 6}},
	product: func(s *side, a, b factor) []*planned { return s.product384(a, b, false) },
	square:  func(s *side, a factor) []*planned { return s.product384(a, a, true) },
	carry:   func(_ *side, x []*planned) []*planned { return x },
	format:  "An element is eight signed limbs at the bits 48i, loose within ±5·2^46, fresh in [−2^44, 17·2^44].",
	legend: "↑ is 12 bits, so hi(c) counts 2^51 in lanes and 2^52 in general registers.\n" +
		" * P and R are the columns of the low and the high halves, M those of the differences Δ·δ, and S[j] = P[4+j] + R[j].\n" +
		" * The columns are P0 to P3, S[j] + P[j] + M[j] from 4 on, P3 + R3 + M3, S[j] + R[4+j] + M[4+j] from 8 on, R3 to R6.\n" +
		" * Within each of the parts P, R and M the names p, r and s mean the same for halves of two limbs (quarter).\n" +
		" * The fold uses x^8 = 1 + x² + z·(x² − 1) for x = 2^48, z = 2^32. h[j] is word 8 + j, or zero for j < 0, with\n" +
		" * (1 + z)·word 14 added from h0 on and (1 + z)·word 15 from h1 on. Below limb 7, h[0] is h0', which also has the carry of\n" +
		" * v(7). Limb j is the low 32 bits of c(j), the low 16 of v(j) above them, and the carry of v(j − 1)."}

// Factors are moved up by so many bits. More would not fit a word: differences of differences have 51 bits. With less,
// the high sums would move up by more than the three bits of adr.
const raise384 = 12

// schoolbook adds the columns of a·b to c, which has these names. In a square b is a or −a.
func (s *side) schoolbook(c []twoSums, names []string, a, b []*planned, square bool) {
	n := len(a)
	up, twice := make([]raised, n), make([]*planned, n)
	for i := n - 1; i >= 0; i-- {
		up[i] = s.raise(a[i], raise384)
		if square {
			twice[i] = s.add(b[i], b[i])
		}
	}
	for turn := range n { // a term for each column in turn
		for k := 2*n - 2; k >= 0; k-- {
			i := min(k, n-1) - turn
			if j := k - i; i < 0 || j >= n || square && i > j {
				continue
			} else if square && i < j {
				c[k] = s.term(c[k], up[i], twice[j]).to(names[k])
			} else {
				c[k] = s.term(c[k], up[i], b[j]).to(names[k])
			}
		}
	}
}

// quarter adds the seven columns of a·b to c, for four limbs each. With P, R and M the columns of the low halves, the high
// halves and the differences of halves (Karatsuba), they are P0, P1, P2 + R0 + P0 + M0, P1 + R1 + M1,
// P2 + R0 + R2 + M2, R1 and R2.
func (s *side) quarter(c []twoSums, names []string, a, b []*planned, square bool) {
	if square {
		s.schoolbook(c, names, a, b, true)
		return
	}
	r := make([]twoSums, 3)
	s.schoolbook(r, strings.Fields("r0 r1 r2"), a[2:], b[2:], false)
	p := []twoSums{{}, {}, r[0].called("r0")}
	r[1].called("r1")
	r[2].called("r2")
	s.schoolbook(p, strings.Fields("p0 p1 s0"), a[:2], b[:2], false)
	p[0].called("p0")
	p[1].called("p1")
	p[2].called("s0")
	c[2] = s.join(c[2], s.join(p[2], p[0]))
	c[3] = s.join(c[3], s.join(r[1], p[1]))
	c[4] = s.join(c[4], s.join(p[2], r[2]))
	var da, db []*planned
	for j := range 2 {
		c[j] = s.join(c[j], p[j])
		c[5+j] = s.join(c[5+j], r[1+j])
		da, db = append(da, s.sub(a[j], a[2+j])), append(db, s.sub(b[2+j], b[j]))
	}
	s.schoolbook(c[2:5], names[2:5], da, db, false)
}

// product384 cuts in the same way into halves of four limbs; the legend above has the columns. What waits is parked.
// with may change the lower words before the fold.
func (s *side) product384(a, b factor, square bool, with ...func(k int, w *planned) *planned) []*planned {
	if s.vector && s.neon {
		return s.pairs384(a, b, square)
	} else if s.small {
		return s.pieces384(a, b, square)
	} else if s.neon && square {
		return s.fold384(s.columns384(a, b, square))
	}
	half := func(x factor, from int) []*planned { return []*planned{x(from), x(from + 1), x(from + 2), x(from + 3)} }
	// word is what stands at the place of column c: its rest, and the high sum of the column below.
	word := func(k int, c, below twoSums) *planned {
		return s.addUp(s.rest(c), below.high, below.scale-48).called("word %d", k)
	}

	s.note("R: the high halves, and the words 12 to 15")
	ah := half(a, 4)
	bh := ah
	if !square {
		bh = half(b, 4)
	}
	r := make([]twoSums, 7)
	names := strings.Fields("R0 R1 R2 R3 R4 R5 R6")
	s.quarter(r, names, ah, bh, square)
	for k := range r {
		r[k].called("%s", names[k])
	}
	top := s.park(word(12, r[4], r[3]), word(13, r[5], r[4]), word(14, r[6], r[5]), s.shl(r[6].high, r[6].scale-48).called("word 15"))
	parked := s.park(r[3].low, r[3].high, r[4].low, r[4].high, r[5].low, r[5].high, r[6].low, r[6].high)
	upper := func(k int) twoSums { return twoSums{parked(2*k - 6), parked(2*k - 5), r[k].rest, r[k].scale} }

	s.note("P: the low halves, added to R0 to R2 from column 4 on, and the words 0 to 3")
	al := half(a, 0)
	bl := al
	if !square {
		bl = half(b, 0)
	}
	var d []*planned
	for j := range 4 {
		d = append(d, s.sub(al[j], ah[j]).after("Δ@", al[j]), s.sub(bh[j], bl[j]).after("δ@", bl[j]))
	}
	differences := s.park(d...)
	p := append(make([]twoSums, 4), r[:3]...)
	names = strings.Fields("P0 P1 P2 P3 S0 S1 S2")
	s.quarter(p, names, al, bl, square)
	for k := range p {
		p[k].called("%s", names[k])
	}
	c := make([]twoSums, 12) // the columns 3 to 11
	for j := range 3 {
		c[4+j] = s.join(p[4+j], p[j])
		c[8+j] = s.join(p[4+j], upper(4+j))
	}
	c[3], c[7] = p[3], s.join(p[3], upper(3))
	bottom := s.park(s.rest(p[0]).called("word 0"), word(1, p[1], p[0]), word(2, p[2], p[1]), word(3, p[3], p[2]))

	s.note("M: the differences, added to the columns 4 to 10, and the words 4 to 11")
	var da, db []*planned
	for j := range 4 {
		da, db = append(da, differences(2*j)), append(db, differences(2*j+1))
	}
	for k := range names {
		names[k] = fmt.Sprint("column ", 4+k)
	}
	s.quarter(c[4:11], names, da, db, square)
	c[11] = upper(3)
	for k, name := range names {
		c[4+k].called("%s", name)
	}
	w := make([]*planned, 16)
	for k := 11; k >= 4; k-- {
		w[k] = word(k, c[k], c[k-1])
	}
	for j := 3; j >= 0; j-- {
		w[12+j], w[j] = top(j), bottom(j)
	}
	for _, change := range with {
		for k := 7; k >= 0; k-- {
			w[k] = change(k, w[k])
		}
	}
	return s.fold384(w)
}

// splice returns the low 32 bits of c, or none if it is nil, and the low 16 bits of v above them.
func (s *side) splice(c, v *planned) *planned {
	r := between(0, 1<<48-1)
	if !s.vector {
		x := s.op(pipeWord, false, r, "ubfiz x@, x@, #32, #16", v)
		if c != nil {
			low := s.op(pipeWord, false, r, "and x@, x@, #0xffffffff", c).says("low half of @", c)
			x = s.op(pipeWord, false, r, "orr x@, x@, x@", low, x.says("cut of z·@", v))
		}
		return x
	}
	var x *planned
	if c == nil {
		x = s.wrapUp(v, 32).says("z·@", v)
	} else {
		x = s.op(pipeVector, true, extent{}, "trn1 v@.4s, v@.4s, v@.4s", c, v).says("low halves of @, @", c, v)
	}
	return s.op(pipeVector, true, r, "and v@.16b, v@.16b, v@.16b", x, s.ones(48))
}

// fold384 reduces the sixteen words w at the powers of x = 2^48 by x^8 = 1 + x² + z·(x² − 1), for z = 2^32, and
// carries. With h the upper eight, h[6] and h[7] come back above x^8 and are first added to the others: z·h is cut at
// 48 bits. Then limb j stands for c + z·v, with c = w[j] + h[j] + h[j−2] and v = h[j−2] − h[j].
func (s *side) fold384(w []*planned) []*planned {
	s.note("fold: c(j) = word j + h[j] + h[j−2], v(j) = h[j−2] − h[j] + c(j)/z")
	defer s.resume()
	h, limbs := w[8:], make([]*planned, 8)
	for j := 7; j >= 6; j-- {
		h[j-5] = s.addDown(h[j-5], h[j], 16).called("h%d", j-5)
		h[j-6] = s.add(s.add(h[j-6], h[j]), s.splice(nil, h[j]).after("cut of z·@", h[j]))
	}
	h[0].called("h0")
	for j := 7; j >= 0; j-- {
		c := s.add(w[j], h[j])
		var v *planned
		if j >= 2 {
			c, v = s.add(c, h[j-2]), s.sub(h[j-2], h[j])
		} else {
			v = s.neg(h[j])
		}
		v = s.addDown(v, c.called("c(%d)", j), 32).called("v(%d)", j)
		limbs[j] = s.splice(c, v).says("low bits of @, @", c, v)
		if j == 7 { // the carry stands at x^8, and h[0] is not yet read
			h[0] = s.addDown(h[0], v, 16).called("h0'")
		} else {
			limbs[j+1] = s.addDown(limbs[j+1], v, 16)
		}
	}
	return limbs
}

func field384SVE(f *file) { sve384.limbs48(f) }

// limbs48 writes the units of a field with these limbs.
func (field sveField) limbs48(f *file) {
	name := field.name
	field.twice(f)
	field.products(f)
	if field.neon {
		field.stepPairs(f)
	} else {
		field.step(f)
	}
	field.open(f)
	field.fresh.plus(field.fresh.negated()).within(field.loose) // LESS is MINUS
	unit(f, "", "ADD and SUB end in one step of carries, all limbs at once. The carry of the last limb is folded.",
		"Operands are loose, so carries lie in [−3, 2], and results are fresh.")
	sve384.fresh.negated().within(sve384.loose)
	for _, op := range []string{"ADD", "SUB"} {
		each(f, op, name, func() {
			vectors(f, "ld", 0, 8, "{a}", 64)
			vectors(f, "ld", 4, 8, "{b}", 64)
			for i := range 4 {
				f.op("%s %s, %[2]s, %s", strings.ToLower(op), v2(i), v2(4+i))
			}
			carry48(f)
			vectors(f, "st", 0, 8, "{d}", 64)
		})
	}
	moves(f, name, 8)
	scanA64(f, name, 8, func() { negateWords(f, 8) })
	unit(f, "", "SET cuts six words into limbs, and GET goes on as in NEON.")
	w := xs(5, 9)
	f.line("LSET%s:", name)
	words(f, "ld", w[:6], "{a}", 0)
	for i := range 8 {
		cutLimb(f, "x14", w, 48, i)
		f.op("str x14, [{d}, #%d]", 8*i)
	}
	f.op("b Lnext%s", name)
	f.line("LGET%s:", name)
	words(f, "ld", w[:8], "{a}", 0)
	f.op("b Lget384")
}

// carry48 is one step of carries on the limbs in v0 to v3.
func carry48(f *file) {
	f.ops("movi v31.16b, #0", "movi v30.2d, #0xffffffffffff")
	for i := range 4 {
		f.op("sshr %s, %s, #48", v2(4+i), v2(i))
		f.op("and %s, %[1]s, v30.16b", v16(i))
	}
	f.note("the carries, one limb up, in v16 to v19, and t, that of limb 7, in the first lane of v20 beside zero")
	timesX(f, 16, 4, 4, 8)
	f.note("t·x^8: limb 0 takes t − z·t, and limb 2 t + z·t")
	asm(f, `
				shl v21.2d, v20.2d, #32
				add v16.2d, v16.2d, v20.2d
				add v17.2d, v17.2d, v20.2d
				sub v0.2d, v0.2d, v21.2d
				add v1.2d, v1.2d, v21.2d`)
	for i := range 4 {
		f.op("add %s, %[1]s, %s", v2(i), v2(16+i))
	}
}
