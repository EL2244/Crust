package main

import (
	"fmt"
	"maps"
	"slices"
	"strings"
)

// TWICE for P-521 in NEON. Five products of a doubling are those of neon521.go, and three are made beside them in
// general registers, as in sve521.go: on two sums (twosums.go), since a plan does not follow the flags that
// mul521Words uses. Their limbs lie in the scratch as whole words, which may look like addresses (columns384). TWICE
// doubles public points only (fastp_new_comb in comb.c; tests/program_test.c), so that shows nothing secret.

// neon521 is the range of limb i.
func neon521(i int) extent {
	if i == 17 {
		return between(-1<<27-64, 1<<27+64)
	}
	return between(-1<<28-64, 1<<28+64)
}

// limbAt521 is the offset of the pair of limbs i and i + 9 in an element.
func limbAt521(i int) int { p := pairAt(0, i); return 16*p.reg + 8*p.half }

// joined reads the element at an offset of the memory, a sum of weight elements, as words a[2k] + 2^29·a[2k+1].
func (s *side) joined(at region, weight int, name string) (w []*planned) {
	return s.joinedAt(s.address(at).called("&%s", name), at.word, weight, name)
}

func (s *side) joinedAt(from *planned, word func(at int) []any, weight int, name string) (w []*planned) {
	var a [18]*planned
	for i := range 9 {
		for _, j := range []int{i, i + 9} {
			a[j] = &planned{extent: neon521(j).times(between(0, int64(weight)))}
		}
		s.load(fmt.Sprintf("ldpsw x@, x@, [x@, #%d]", limbAt521(i)), []*planned{a[i], a[i+9]}, word(limbAt521(i)), from)
		a[i].says(fmt.Sprintf("limbs %d and %d at @", i, i+9), from)
	}
	for k := range 9 {
		lo, hi := a[2*k], a[2*k+1]
		w = append(w, s.op(pipeMul, false, lo.plus(hi.up(29)), "add x@, x@, x@, lsl #29", lo, hi))
	}
	return numbered(name, w)
}

// split cuts words at the bits 58k into limbs with their signs, carries once, and stores the element.
func (s *side) split(w []*planned, at region) {
	s.splitTo(w, func() *planned { return s.address(at) }, at.word)
}

func (s *side) splitTo(w []*planned, address func() *planned, word func(at int) []any) {
	s.note("split: into limbs of 29 bits")
	defer s.resume()
	var a [18]*planned
	var left [9]*planned // what lies above the two limbs of a word, rounded
	for k, x := range w {
		top := 29 - oneIf(k == 8)
		a[2*k] = s.op(pipeWord, false, between(-1<<28, 1<<28-1), "sbfx x@, x@, #0, #29", x)
		x = s.add(x, s.power(28))
		a[2*k+1] = s.op(pipeWord, false, between(-1<<(top-1), 1<<(top-1)-1), fmt.Sprintf("sbfx x@, x@, #29, #%d", top), x)
		left[k] = s.add(x, s.power(28+top))
	}
	for k := range 9 {
		below := (k + 8) % 9
		a[2*k] = s.addDown(a[2*k], left[below], 58-oneIf(below == 8))
		a[2*k].within(neon521(2 * k))
	}
	numbered("limb ", a[:])
	to := address()
	for i := range 9 {
		s.store(fmt.Sprintf("stp w@, w@, [x@, #%d]", limbAt521(i)), word(limbAt521(i)), a[i], a[i+9], to)
		delete(s.held, word(limbAt521(i))[0]) // one extent for both; loads take those of neon521, which hold
	}
}

// twiceOnColumns is fastp_plane_double of formulas.c on σ, η, t and w = H − σ.
const twiceOnColumns = `e ~ w - t; scalar: e1 = e; scalar: E = e1*e1; scalar: T = t*t
	ww := w*w; g := σ*e; F = g - ww; G = g
	scalar: η = F*η; t = F*F; GE := G*E; σ = GE; w = F*T - GE`

// twice521NEON has σ, t and w in limbs and η in words, all in the scratch. Products wait as columns.
// In product521NEON a lane of 32 bits holds six limbs of the first factor or two of the second, so only the
// second may be a sum of two, as e is. A column of a product is below 33.1·2^56, and of G twice that, so one of F, with
// its bias, is below 99.3·2^56 + 2^57 + 2^28 < 2^63. Extents do not follow the part in NEON. TestTwice follows the text of
// the whole unit: its ranges for all inputs, its results on random numbers.
func twice521NEON(f *file) {
	const sigma, t, w, e, g, ff, ee, tt, columns, eta = 0, 80, 160, 240, 320, 400, 480, 560, 640, 784
	// element loads or stores v[r] to v[r+4]; x1 points to the scratch.
	element := func(f *file, how string, r, at int) {
		f.op("%sp q%d, q%d, [x1, #%d]", how, r, r+1, at)
		f.op("%sp q%d, q%d, [x1, #%d]", how, r+2, r+3, at+32)
		f.op("%sr d%d, [x1, #%d]", how, r+4, at+64)
	}
	linear := func(f *file, op string, a, b int) {
		element(f, "ld", 0, a)
		element(f, "ld", 16, b)
		for i := range 5 {
			f.op("%s %s, %[2]s, %s", op, v4(i), v4(16+i))
		}
	}
	state := func() (*plan, *side) {
		p := new(plan)
		p.room(eta + 80)
		_, words := p.sides()
		return p, words
	}
	const d4 = "add x2, {d}, #4*72"
	places := []int{sigma, e, t, w} // of d[4] to d[7] on the way in and out

	names := map[int]string{sigma: "σ", t: "t", w: "w", e: "e", g: "G", ff: "F", ee: "E", tt: "T", columns: "columns", eta: "η"}
	unit(f, "", "TWICE on P-521: fastp_plane_double of formulas.c on d[4] to d[7] = (σ, η, t, H), with w = H − σ in place of H.",
		"With e = w − t, G = σ·e, F = G − w², E = e² and T = t², a doubling sets σ = G·E, η = F·η, t = F² and w = F·T − G·E.",
		"A remark begins with the value that its part makes; T and w without brackets are such values. In the parts in NEON, what",
		"follows is explained at MUL and SQR on P-521. The scalar parts, E, T and next η, work on nine words at the bits 58i, as",
		"TWICE in SVE2 does. The legend below is theirs, and a limb in it is such a word; loads and split name limbs of 29 bits.",
		legend, sve521.legend)
	f.line("LTWICE521:")
	f.ops(d4, fmt.Sprintf("add x1, {mem}, #%d", scratchAt))
	f.ops("ldr x5, [sp, #{framePairs}]", "cbz x5, Ltwice521_small")
	f.note("σ, η, t and H to the places of σ, e, t and w in the scratch")
	for _, at := range places {
		vectors(f, "ld", 0, 9, "x2", 72)
		element(f, "st", 0, at)
	}
	f.note("w = H − σ")
	linear(f, "sub", w, sigma)
	step521NEON(f)
	element(f, "st", 0, w)
	f.note("η, which has come to the place of e, goes to its own in words")
	p, words := state()
	for k, x := range numbered("η'", allWithin(words.carry521(words.joined(region{"x1", e}, 1, "η")), sve521.fresh)) {
		words.put(x, scratchAt+eta+8*k)
	}
	p.write(f)

	f.line("\t.p2align 5\nLtwice521:")
	p, words = state()
	p.pace = pace{6, 4, 48, 48, 3, 6}
	lines := handOf(twiceOnColumns)
	product := func(f *file, a, b int) [9]int {
		return product521NEON(f, func(r int) { element(f, "ld", r, a) }, func(r int) { element(f, "ld", r, b) })
	}
	square := func(f *file, a int) [9]int {
		element(f, "ld", 0, a)
		return square521NEON(f)
	}
	joined := func(at int) []*planned { return words.joined(region{"x1", at}, 1+oneIf(at == e), names[at]) }
	carried := func(f *file, c [9]int, to int, quick bool) {
		carry521NEON(f, c, quick)
		element(f, "st", 0, to)
	}
	keep := func(f *file, c [9]int) {
		f.note("kept")
		for k, r := range c {
			f.op("str q%d, [x1, #%d] // column %d", r, columns+16*k, k)
		}
	}
	lessKept := func(f *file, c [9]int) (d [9]int) { // names above 31 are as good as any to the plan
		f.note("less kept")
		for k, r := range c {
			d[k] = 40 + k
			f.op("ldr q%d, [x1, #%d] // column %d", d[k], columns+16*k, k)
			f.op("sub %s, %s, %[1]s // column %[3]d", v2(d[k]), v2(r), k)
		}
		return d
	}
	var where []string
	for _, at := range slices.Sorted(maps.Keys(names)) {
		where = append(where, fmt.Sprintf("%s %d (%d)", names[at], at, scratchAt+at))
	}
	f.note("One doubling. Places from x1, and in brackets from x28: %s,\n\t * and from (%d) on values that are parked or spilled",
		strings.Join(where, ", "), scratchAt+eta+80)
	p.heading(lines.next("e", "e"))
	p.text(f, func(f *file) {
		linear(f, "sub", w, t)
		element(f, "st", 0, e)
	})
	p.heading(lines.next("E", "e1 E"))
	words.split(words.squareColumns521(words.park(numbered("e'", words.carry521(joined(e)))...)), region{"x1", ee})
	p.heading(lines.next("T", "T"))
	words.split(words.squareColumns521(words.park(joined(t)...)), region{"x1", tt})
	p.text(f, func(f *file) {
		f.heading(lines.next("w²", "ww"))
		keep(f, square(f, w))
		f.heading(lines.next("G", "g"))
		c := product(f, sigma, e)
		f.heading(lines.next("F", "F"))
		carried(f, lessKept(f, c), ff, true) // quick: the other way writes v29, where c[0] still waits
		f.heading(lines.next("G", "G"))
		carried(f, c, g, false)
	})
	p.heading(lines.next("next η", "η"))
	old := func(k int) *planned { return words.get(scratchAt+eta+8*k, sve521.fresh).called("η%d", k) }
	for k, x := range numbered("Fη", allWithin(words.product521(words.park(joined(ff)...), old), sve521.fresh)) {
		words.put(x, scratchAt+eta+8*k)
	}
	p.text(f, func(f *file) {
		f.heading(lines.next("next t", "t"))
		carried(f, square(f, ff), t, false)
		f.heading(lines.next("next σ", "GE σ"))
		c := product(f, g, ee)
		keep(f, c)
		carried(f, c, sigma, false)
		f.heading(lines.next("next w", "w"))
		carried(f, lessKept(f, product(f, ff, tt)), w, true)
	})
	lines.done()
	p.write(f)
	f.ops("sub {n}, {n}, #1", "cbnz {n}, Ltwice521")

	f.note("η back to limbs, at the place of e")
	p, words = state()
	var x []*planned
	for k := range 9 {
		x = append(x, words.get(scratchAt+eta+8*k, sve521.fresh).called("η%d", k))
	}
	words.split(x, region{"x1", e})
	p.write(f)
	f.note("H = w + σ")
	f.op(d4)
	linear(f, "add", w, sigma)
	step521NEON(f)
	element(f, "st", 0, w)
	f.note("σ, η, t and H to d[4] to d[7]")
	for _, at := range places {
		element(f, "ld", 0, at)
		vectors(f, "st", 0, 9, "x2", 72)
	}
	f.op("b Lnext521")
}
