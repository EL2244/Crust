package main

import (
	"fmt"
	"slices"
)

// Squares and products of neon521 in general registers, on the limbs of 29 bits themselves. Neoverse N1 takes one cycle
// for such a term (smaddl) and seven for a product of words.

// A region is an element or nine pairs of columns, so many bytes behind x1, the scratch, or x0.
type region struct {
	base string
	at   int
}

func (e region) places(at, words int) (list []any) {
	for k := range words {
		if e.base == "x1" {
			list = append(list, scratchAt+e.at+at+8*k)
		} else {
			list = append(list, [2]any{e.base, e.at + at + 8*k})
		}
	}
	return list
}

func (s *side) address(e region) *planned {
	x := s.op(pipeWord, false, extent{}, fmt.Sprintf("%s x@, %s, #%d", []string{"add", "sub"}[oneIf(e.at < 0)], e.base, max(e.at, -e.at)))
	x.address = true
	return x
}

// limbs521 loads the limbs of a fresh element.
func (s *side) limbs521(e region, name string) (a [18]*planned) {
	from := s.address(e).called("&%s", name)
	for i := range 9 {
		a[i], a[i+9] = &planned{extent: neon521(i)}, &planned{extent: neon521(i + 9)}
		s.load(fmt.Sprintf("ldpsw x@, x@, [x@, #%d]", limbAt521(i)), []*planned{a[i], a[i+9]}, e.places(limbAt521(i), 1), from)
		a[i].says(fmt.Sprintf("limbs %d and %d at @", i, i+9), from)
	}
	numbered(name, a[:])
	return a
}

// more adds x·y to the sum, which may be empty.
func (s *side) more(sum, x, y *planned) *planned {
	if r := x.times(y.extent); sum == nil {
		return s.op(pipeMadd, false, r, "smull x@, w@, w@", x, y).says("@·@", x, y)
	} else {
		return s.op(pipeMadd, false, r.plus(sum.extent).fits(), "smaddl x@, w@, w@, x@", x, y, sum).says("@·@", x, y)
	}
}

// squareLimbs521 returns the columns of a². Terms off the diagonal count twice, and so do those above 2^522 = 2. A sum is
// doubled when the terms that count more are in it.
func (s *side) squareLimbs521(a [18]*planned) (c [18]*planned) {
	for k := range c {
		var sum *planned
		for doubled := 2; doubled >= 0; doubled-- {
			if sum != nil {
				sum = s.add(sum, sum)
			}
			for i := range 18 {
				if j := (k - i + 18) % 18; i <= j && oneIf(i < j)+oneIf(i+j >= 18) == doubled {
					sum = s.more(sum, a[i], a[j])
				}
			}
		}
		c[k] = sum.called("column %d", k)
	}
	return c
}

// settle521 carries the columns in two chains, from 0 and from 9 on, each of which ends in the first two limbs of the
// other, and stores the element.
func (s *side) settle521(c [18]*planned, to region) {
	s.note("carry")
	defer s.resume()
	cut := func(k int) *planned { // leaves limb k, and returns what lay above it
		bits := 29 - oneIf(k == 17)
		whole := c[k]
		c[k] = s.op(pipeWord, false, between(-1<<(bits-1), 1<<(bits-1)-1), fmt.Sprintf("sbfx x@, x@, #0, #%d", bits), whole)
		rest := s.add(whole, s.power(bits-1))
		return s.op(pipeWord, false, rest.down(bits), fmt.Sprintf("asr x@, x@, #%d", bits), rest)
	}
	var last [2]*planned
	for k := range 9 {
		for h := range 2 {
			if k > 0 {
				c[9*h+k] = s.add(c[9*h+k], last[h])
			}
			last[h] = cut(9*h + k)
		}
	}
	for h := range 2 {
		c[9*h] = s.add(c[9*h], last[1-h])
		c[9*h+1] = s.add(c[9*h+1], cut(9*h))
	}
	at := s.address(to)
	for i := range 9 {
		c[i].within(neon521(i))
		c[i+9].within(neon521(i + 9))
		s.store(fmt.Sprintf("stp w@, w@, [x@, #%d]", limbAt521(i)), to.places(limbAt521(i), 1), c[i], c[i+9], at)
	}
}

func (s *side) squared521(to, from region, name string) {
	s.settle521(s.squareLimbs521(s.limbs521(from, name)), to)
}

// text521 writes on the elements at spots, for plan.text.
type text521 struct{ *file }

func (f text521) element(how string, r int, e region) {
	f.op("%sp q%d, q%d, [%s, #%d]", how, r, r+1, e.base, e.at)
	f.op("%sp q%d, q%d, [%s, #%d]", how, r+2, r+3, e.base, e.at+32)
	f.op("%sr d%d, [%s, #%d]", how, r+4, e.base, e.at+64)
}

func (f text521) product(a, b region) [9]int {
	return product521NEON(f.file, func(r int) { f.element("ld", r, a) }, func(r int) { f.element("ld", r, b) })
}

func (f text521) carried(c [9]int, to region, quick bool) {
	carry521NEON(f.file, c, quick)
	f.element("st", 0, to)
}

func (f text521) keep(c [9]int, to region) {
	for k, r := range c {
		f.op("str q%d, [%s, #%d] // column %d, kept", r, to.base, to.at+16*k, k)
	}
}

// with returns the columns c op those kept, or those kept op c if turned, in the registers from r on. Names above 31 are
// as good as any to the plan.
func (f text521) with(op string, c [9]int, kept region, turned bool, r int) (d [9]int) {
	for k := range c {
		d[k] = r + k
		f.op("ldr q%d, [%s, #%d] // column %d", d[k], kept.base, kept.at+16*k, k)
		x, y := c[k], d[k]
		if turned {
			x, y = y, x
		}
		f.op("%s %s, %s, %s // column %d", op, v2(d[k]), v2(x), v2(y), k)
	}
	return d
}

// sum returns a + b on columns, in the registers from r on.
func (f text521) sum(a, b [9]int, r int) (d [9]int) {
	for k := range a {
		d[k] = r + k
		f.op("add %s, %s, %s // column %d", v2(d[k]), v2(a[k]), v2(b[k]), k)
	}
	return d
}

// widened adds (saddw) or subtracts (ssubw) the limbs of an element to the columns.
func (f text521) widened(op string, c [9]int, e region, r int) (d [9]int) {
	f.element("ld", 90, e)
	for k := range c {
		d[k] = r + k
		if p := pairAt(90, k); p.half == 0 {
			f.op("%s %s, %s, v%d.2s // column %d", op, v2(d[k]), v2(c[k]), p.reg, k)
		} else {
			f.op("%s2 %s, %s, v%d.4s // column %d", op, v2(d[k]), v2(c[k]), p.reg, k)
		}
	}
	return d
}

// negated returns −c.
func (f text521) negated(c [9]int, r int) (d [9]int) {
	for k := range c {
		d[k] = r + k
		f.op("neg %s, %s // column %d", v2(d[k]), v2(c[k]), k)
	}
	return d
}

// stepOnColumns has the products of stepInThrees one by one. Those that wait are kept as columns.
const stepOnColumns = `h = 2*b - 2*X; H ~ b + 2*X; scalar: hh = h*h; N = w - e*m; r = e*n - N
	scalar: rr = r*r; d = N*h; hH := -hh*H; q := d*hh; E = rr + hH
	scalar: EE = E*E; rE := r*E; j = rE + q; K = 2*rE + q
	jN := 2*j*N; D := K*d; J = jN + EE; z = EE*z; EEE = EE*E
	X = z*x + D; b = z*v; e = EEE*e; w := K*J`

// step521 is STEP: fastp_step of formulas.c, with its squares in general registers. Here h is twice the h of fastp_step,
// so hh = h² is twice its I; q = d·hh, and K is its last k. Sums are taken on columns. A column of a product of fresh
// elements is below 33.1·2^56, so three of them fit a word, with the bias of the carry and a limb.
func step521(f *file) {
	room := func(i int) region { return region{"x0", 80 * i} }
	z, e, X, b, x, n, m, v := room(0), room(1), room(2), room(3), room(4), room(5), room(6), room(7)
	h, H, hh, N, r := room(8), room(9), room(10), room(11), room(12)
	at := func(i int) region { return region{"x1", 80 * i} }
	rr, E, d, EE, j, K, J, EEE, w, kept := at(0), at(1), at(2), at(3), at(4), at(5), at(6), at(7), at(8), at(10)
	const frameD, frameX, frameN = framePair, framePair + 8, framePair + 16
	state := func() (*plan, *side) {
		p := new(plan)
		p.room(kept.at + 144)
		p.small = true
		_, words := p.sides()
		return p, words
	}
	// moved copies between an element behind the address in the frame and a spot.
	moved := func(p *plan, frame, offset int, e region, in bool) {
		from := &planned{address: true}
		p.load(fmt.Sprintf("ldr x@, [sp, #%d]", frame), []*planned{from}, nil)
		if offset != 0 {
			from = p.op(pipeWord, false, extent{}, fmt.Sprintf("%s x@, x@, #%d", map[bool]string{true: "add", false: "sub"}[offset > 0], max(offset, -offset)), from)
			from.address = true
		}
		for k := 0; k < 9; k += 2 {
			width, q := "q", &planned{vector: true}
			if k == 8 {
				width = "d"
			}
			there, here := fmt.Sprintf("r %s@, [x@, #%d]", width, 8*k), fmt.Sprintf("r %s@, [%s, #%d]", width, e.base, e.at+8*k)
			if places := e.places(8*k, min(2, 9-k)); in {
				p.load("ld"+there, []*planned{q}, operands, from)
				p.add(&instr{text: "st" + here, pipe: pipeStore, in: []*planned{q}, places: places})
			} else {
				p.add(&instr{text: "ld" + here, pipe: pipeLoad, out: []*planned{q}, places: places})
				p.add(&instr{text: "st" + there, pipe: pipeStore, in: []*planned{q, from}, places: operands})
			}
		}
	}
	unit(f, "", "STEP on P-521: fastp_step of formulas.c (gen/limbs521.go). x0 is d moved up to a multiple of 16, and x1 points to the",
		"scratch. Elements lie 80 bytes apart behind both; w is kept as columns. The frame has d and the addresses of the column.")
	f.let("frameD", frameD, "frameX", frameX, "scratch", scratchAt)
	asm(f, `
	LSTEP521:
		str {d}, [sp, #{frameD}]
		sub x5, {n}, #1
		mov x6, #72
		madd {a}, x5, x6, {a}
		madd {b}, x5, x6, {b}
		stp {a}, {b}, [sp, #{frameX}]
		add {d}, {d}, #15
		and {d}, {d}, #-16
		add x1, {mem}, #{scratch}`)
	p, words := state()
	for i, to := range []region{z, e, X, h, b} {
		moved(p, frameD, 72*(15+i), to, true)
	}
	p.text(f, func(file *file) {
		f := text521{file}
		f.op("movi v60.16b, #0")
		f.keep(f.widened("saddw", [9]int{60, 60, 60, 60, 60, 60, 60, 60, 60}, h, 40), w)
	})
	p.write(f)

	var text func(heading string, body func(f text521))
	{
		const label = "Lstep521"
		f.line("\t.p2align 5\n%s:", label)
		p, words = state()
		p.order = "step521"
		lines := handOf(stepOnColumns)
		text = func(heading string, body func(f text521)) {
			p.heading(heading)
			p.text(f, func(f *file) { body(text521{f}) })
		}
		squared := words.squared521
		times := func(heading string, to, a, b region) {
			text(heading, func(f text521) { f.carried(f.product(a, b), to, false) })
		}
		p.heading("column: x, v, n and m")
		moved(p, frameX, 0, x, true)
		moved(p, frameX, -72, v, true)
		moved(p, frameN, 0, n, true)
		moved(p, frameN, 72, m, true)
		text(lines.next("h", "h H"), func(f text521) {
			f.element("ld", 40, b)
			f.element("ld", 45, X)
			for i := range 5 {
				f.op("sub %s, %s, %s", v4(i), v4(40+i), v4(45+i))
				f.op("add %s, %[1]s, %[1]s", v4(i))
				f.op("add %s, %[1]s, %s", v4(40+i), v4(45+i))
				f.op("add %s, %[1]s, %s", v4(40+i), v4(45+i))
			}
			step521NEON(f.file)
			f.element("st", 0, h)
			f.element("st", 40, H)
		})
		p.heading(lines.next("hh", "hh"))
		squared(hh, h, "h")
		text(lines.next("N", "N"), func(f text521) { f.carried(f.with("sub", f.product(e, m), w, true, 40), N, false) })
		text(lines.next("r", "r"), func(f text521) { f.carried(f.widened("ssubw", f.product(e, n), N, 40), r, false) })
		p.heading(lines.next("rr", "rr"))
		squared(rr, r, "r")
		text(lines.next("d", "d"), func(f text521) { f.carried(f.product(N, h), d, false) })
		text(lines.next("hH", "hH"), func(f text521) { f.keep(f.negated(f.product(hh, H), 40), w) })
		text(lines.next("q", "q"), func(f text521) { f.keep(f.product(d, hh), kept) })
		text(lines.next("E", "E"), func(f text521) {
			c := f.columns(w, 40)
			f.carried(f.widened("saddw", c, rr, 50), E, false)
		})
		p.heading(lines.next("EE", "EE"))
		squared(EE, E, "E")
		text(lines.next("j", "rE j K"), func(f text521) {
			c := f.product(r, E)
			sum := f.with("add", c, kept, false, 40)
			twice := f.sum(sum, c, 50)
			f.carried(sum, j, false)
			f.carried(twice, K, false)
		})
		text(lines.next("jN", "jN"), func(f text521) { c := f.product(j, N); f.keep(f.sum(c, c, 40), w) })
		text(lines.next("D", "D"), func(f text521) { f.keep(f.product(K, d), kept) })
		text(lines.next("J", "J"), func(f text521) {
			c := f.columns(w, 40)
			f.carried(f.widened("saddw", c, EE, 50), J, false)
		})
		times(lines.next("z", "z"), z, EE, z)
		times(lines.next("EEE", "EEE"), EEE, EE, E)
		text(lines.next("X", "X"), func(f text521) { f.carried(f.with("add", f.product(z, x), kept, false, 40), X, false) })
		times(lines.next("b", "b"), b, z, v)
		times(lines.next("e", "e"), e, EEE, e)
		text(lines.next("w", "w"), func(f text521) { f.keep(f.product(K, J), w) })
		lines.done()
		p.write(f)
		asm(f, `
		ldp x5, x6, [sp, #{frameX}]
		sub x5, x5, #72
		sub x6, x6, #72
		stp x5, x6, [sp, #{frameX}]
		sub {n}, {n}, #1
		cbnz {n}, `+label)

	}
	p, words = state()
	text("w: carried", func(f text521) {
		c := f.columns(w, 40)
		f.carried(c, h, false)
	})
	for i, from := range []region{z, e, X, h, b} {
		moved(p, frameD, 72*(15+i), from, false)
	}
	p.write(f)
	f.op("b Lnext521")
}

// twiceSmall is twiceOnColumns with other parts in general registers.
const twiceSmall = `e0 ~ w - t; e = e0; scalar: E = e*e; scalar: T = t*t
	ww := w*w; g := σ*e0; F = g - ww; G = g
	scalar: t = F*F; GE := G*E; σ = GE; η = F*η; w = F*T - GE`

// twiceSmall521 is TWICE for cores without FASTP_PAIRS, as twice521NEON, with three squares in general registers.
func twiceSmall521(f *file) {
	at := func(i int) region { return region{"x1", 80 * i} }
	sigma, eta, t, w, e, G, F, E, T, kept := at(0), at(1), at(2), at(3), at(4), at(5), at(6), at(7), at(8), at(9)
	unit(f, "", "TWICE on P-521 without FASTP_PAIRS (gen/limbs521.go): the doubling of the unit above, with E, T and the next t in",
		"general registers, on limbs. x1 points to the scratch, where σ, η, t, w, e, G, F, E, T and columns lie 80 bytes apart.")
	g := text521{f}
	linear := func(f text521, op string, a, b, to region) {
		f.element("ld", 0, a)
		f.element("ld", 16, b)
		for i := range 5 {
			f.op("%s %s, %[2]s, %s", op, v4(i), v4(16+i))
		}
		step521NEON(f.file)
		f.element("st", 0, to)
	}
	f.line("Ltwice521_small:")
	for i := range 4 {
		vectors(f, "ld", 0, 9, "x2", 72)
		g.element("st", 0, at(i))
	}
	f.note("w = H − σ")
	linear(g, "sub", w, sigma, w)
	f.line("\t.p2align 5\nLdouble521:")
	p, lines := &plan{order: "double521", small: true}, handOf(twiceSmall)
	p.room(12 * 80)
	_, words := p.sides()
	text := func(heading string, body func(f text521)) {
		p.heading(heading)
		p.text(f, func(f *file) { body(text521{f}) })
	}
	raw := at(11)
	text(lines.next("e", "e0 e"), func(f text521) {
		f.element("ld", 0, w)
		f.element("ld", 16, t)
		for i := range 5 {
			f.op("sub %s, %[1]s, %s", v4(i), v4(16+i))
		}
		f.element("st", 0, raw)
		step521NEON(f.file)
		f.element("st", 0, e)
	})
	p.heading(lines.next("E", "E"))
	words.squared521(E, e, "e")
	p.heading(lines.next("T", "T"))
	words.squared521(T, t, "t")
	text(lines.next("w²", "ww"), func(f text521) {
		f.element("ld", 0, w)
		f.keep(square521NEON(f.file), kept)
	})
	text(lines.next("G", "g F G"), func(f text521) {
		c := f.product(sigma, raw)
		f.carried(f.with("sub", c, kept, false, 40), F, true)
		f.carried(c, G, false)
	})
	p.heading(lines.next("next t", "t"))
	words.squared521(t, F, "F")
	text(lines.next("next σ", "GE σ"), func(f text521) {
		c := f.product(G, E)
		f.keep(c, kept)
		f.carried(c, sigma, false)
	})
	text(lines.next("next η", "η"), func(f text521) { f.carried(f.product(F, eta), eta, false) })
	text(lines.next("next w", "w"), func(f text521) { f.carried(f.with("sub", f.product(F, T), kept, false, 40), w, false) })
	lines.done()
	p.write(f)
	f.ops("sub {n}, {n}, #1", "cbnz {n}, Ldouble521")
	f.note("H = w + σ")
	linear(g, "add", w, sigma, w)
	f.op("add x2, {d}, #4*72")
	for i := range 4 {
		g.element("ld", 0, at(i))
		vectors(f, "st", 0, 9, "x2", 72)
	}
	f.op("b Lnext521")
}

// productLimbs521 returns the columns of a·b, cut once at u = 2^261 (Karatsuba). With a = a0 + u·a1, L = a0·b0, H = a1·b1
// and M = (a0 − a1)·(b0 − b1), it is L + 2H + u·(L + H − M). Each of the three has columns k and k + 9, written L, L' and so
// on. With U = L' + H' and V = L + H, column k is V + H + 2(U − M'), and column k + 9 is U + H' + V − M. limb(e, i) loads
// limb i of factor e.
func (s *side) productLimbs521(half func(e, h int) [9]*planned) (c [18]*planned) {
	block := func(name string, op string, h int, start func(k int) *planned) (sums []*planned) {
		s.note(name)
		a, b := half(0, h), half(1, h)
		for k := range 18 {
			sum := start(k)
			for i := max(0, k-8); i <= min(k, 8); i++ {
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
	H := s.park(block("H", "smaddl", 1, func(int) *planned { return nil })[:17]...)
	VU := s.park(block("V, U", "smaddl", 0, func(k int) *planned {
		if k == 17 {
			return nil
		}
		return H(k)
	})[:17]...)
	M := block("M", "smsubl", 2, func(k int) *planned {
		switch {
		case k < 8:
			return s.add(s.add(VU(k), VU(k+9)), H(k+9))
		case k == 8:
			return VU(k)
		case k < 17:
			return VU(k)
		}
		return nil
	})
	for k := range 9 {
		c[k+9], c[k] = M[k], s.add(VU(k), H(k))
		if k < 8 {
			c[k] = s.op(pipeWord, false, extent{}, "add x@, x@, x@, lsl #1", c[k], M[k+9])
		}
	}
	return c
}

// kept521 stores columns as pairs, for carry521NEON.
func (s *side) kept521(c [18]*planned, to region) {
	at := s.address(to)
	for k := range 9 {
		s.store(fmt.Sprintf("stp x@, x@, [x@, #%d]", 16*k), to.places(16*k, 2), c[k], c[k+9], at)
	}
}

// halves returns the loader of the low limbs (h = 0), the high limbs (1) or their differences (2) of two elements. A limb
// is the low half of a word that is loaded whole, and only that half is read.
func (s *side) halves(from [2]*planned, places func(e, at int) []any) func(e, h int) [9]*planned {
	return func(e, h int) (x [9]*planned) {
		load := func(text string, at *planned, k int, out ...*planned) {
			s.plan.add(&instr{text: text, pipe: pipeLoad, out: out, in: []*planned{at},
				places: slices.Concat(places(e, 8*k), places(e, 8*min(k+1, 8)), places(e, 8*min(k+2, 8)))})
		}
		limb := func(i int) *planned { return &planned{extent: neon521(i), name: fmt.Sprintf("%c%d", "ab"[e], i)} }
		at := from[e]
		if h == 1 {
			at = s.op(pipeWord, false, extent{}, "add x@, x@, #4", at)
			at.address = true
		}
		for k, i := range order521 {
			switch {
			case h == 2:
				lo, hi := limb(i), limb(i+9)
				load(fmt.Sprintf("ldpsw x@, x@, [x@, #%d]", 8*k), at, k, lo, hi)
				x[i] = s.sub(lo, hi)
			case k == 8:
				x[i] = limb(i + 9*h)
				load("ldrsw x@, [x@, #64]", at, k, x[i])
			case k%2 == 0:
				x[i], x[order521[k+1]] = limb(i+9*h), limb(order521[k+1]+9*h)
				load(fmt.Sprintf("ldp x@, x@, [x@, #%d]", 8*k), at, k, x[i], x[order521[k+1]])
			}
		}
		return x
	}
}

func (f text521) columns(at region, r int) (c [9]int) {
	for k := range c {
		c[k] = r + k
		f.op("ldr q%d, [%s, #%d] // column %d", c[k], at.base, at.at+16*k, k)
	}
	return c
}

// three521 makes three products of one instruction, two in lanes and one in general registers. The frame has d, a, b, n
// and the step of b.
func three521(f *file, square, pairs bool) {
	p := &plan{order: fmt.Sprint("three521-", oneIf(square)+2*oneIf(pairs)), small: !pairs, pace: pace{6, 3, 72, 24, 3, 6}, pointers: map[string]*planned{}}
	p.room(144)
	_, words := p.sides()
	kept := region{"x1", 0}
	base := func(operand int) *planned {
		x := &planned{address: true}
		p.load(fmt.Sprintf("ldr x@, [sp, #%d]", framePair+[]int{0, 8, 16, 32}[operand]), []*planned{x}, nil)
		return x
	}
	place := func(k, operand int) *planned {
		x := base(operand)
		if operand == 2 && k > 0 {
			x = p.op(pipeWord, false, extent{}, fmt.Sprintf("add x@, x@, x@, lsl #%d", k-1), x, base(3))
		} else if k > 0 {
			x = p.op(pipeWord, false, extent{}, fmt.Sprintf("add x@, x@, #%d", 72*k), x)
		}
		x.address = true
		return x.called("&%c of product %d", "dab"[operand], k)
	}
	var at [3][3]*planned
	for i := range 9 {
		at[i/3][i%3] = place(i/3, i%3)
	}
	place = func(k, operand int) *planned { return at[k][operand] }
	third := func(int, int) []any { return []any{"x7"} }
	p.heading("scalar: product 2")
	if pairs {
		word := func(int) []any { return third(0, 0) }
		a, b := words.park(words.joinedAt(place(2, 1), word, 2, "a")...), words.park(words.joinedAt(place(2, 2), word, 1, "b")...)
		words.splitTo(words.product521(a, b), func() *planned { return place(2, 0) }, word)
	} else if square {
		load := words.halves([2]*planned{place(2, 1)}, third)
		lo, hi := load(0, 0), load(0, 1)
		a := [18]*planned(slices.Concat(lo[:], hi[:]))
		words.kept521(words.squareLimbs521(a), kept)
	} else {
		words.kept521(words.productLimbs521(words.halves([2]*planned{place(2, 1), place(2, 2)}, third)), kept)
	}
	for k := range 3 - oneIf(pairs) {
		p.heading(fmt.Sprint("lanes: product ", k))
		p.pointers["x4"], p.pointers["x5"], p.pointers["x6"], p.behind = place(k, 0), place(k, 1), place(k, 2), fmt.Sprint("x", 5+k)
		p.text(f, func(file *file) {
			f := text521{file}
			d, a, b := region{"x4", 0}, region{"x5", 0}, region{"x6", 0}
			switch {
			case k == 2:
				f.carried(f.columns(kept, 40), d, !square)
			case square:
				f.element("ld", 0, a)
				f.carried(square521NEON(file), d, false)
			default:
				f.carried(f.product(b, a), d, false)
			}
		})
	}
	p.write(f)
}

// threes521 runs products three at a time. With FASTP_PAIRS the third is one of words, and squares go in pairs.
func threes521(f *file) {
	unit(f, "step=x30", "Three products of one instruction (gen/limbs521.go): two in lanes, and one in general registers, on words with",
		"FASTP_PAIRS and else on limbs, whose columns are short and may look like addresses.")
	f.line("Lthree521:")
	words(f, "st", []string{"{d}", "{a}", "{b}", "{n}", "{step}", "x5"}, "sp", framePair)
	f.op("cmp {code}, #%d", code("SQR"))
	f.op("add x1, {mem}, #%d", scratchAt)
	f.op("b.eq Lthree521_square")
	f.ops("ldr x5, [sp, #{framePairs}]", "cbnz x5, Lthree521_pairs")
	three521(f, false, false)
	f.op("b Lthree521_done")
	f.line("Lthree521_pairs:")
	three521(f, false, true)
	f.op("b Lthree521_done")
	f.line("Lthree521_square:")
	three521(f, true, false)
	f.line("Lthree521_done:")
	words(f, "ld", []string{"{d}", "{a}", "{b}", "{n}", "{step}", "x5"}, "sp", framePair)
	f.ops("add {d}, {d}, #144", "add {a}, {a}, #144", "add {b}, {b}, {step}, lsl #1", "sub {n}, {n}, #2", "b Lproduct521_done")
}

func (e region) word(at int) []any { return e.places(at, 1) }
