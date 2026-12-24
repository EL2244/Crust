package main

import (
	"fmt"
)

// The fields in SVE2, which multiplies words in lanes. An element has a signed limb in each word. Only the low 128
// bits of a register count, whatever the length of vectors: values come from instructions of NEON, which clear
// the bits above, and from mul, mla, sqrdmulh, sqrdmlah and adr, which work lane by lane, on zeros there. Their pages in
// Arm's A64 instruction set (DDI 0602, release 2024-03; 2026-03 for mla) promise data-independent time under DIT, for mla
// with a fixed predicate (DDI 0487K.a, C8.2). mla alone takes a predicate, p0, which has two lanes. A plan loads or makes
// all that it reads, constants too, so no vector register comes in from outside.
//
// Limbs in whole words often have the form of an address, and which ones do depends on secrets, so these fields do not
// keep the rule against Apple's prefetcher (digit in machine.h). No Apple core runs SVE outside streaming mode. The
// prefetchers of other cores lie outside the claims of README.md.
//
// What checks the units within gen/: extents bound each value that has to fit a word; replay and assign (plan.go) hold
// the order and the registers to the plan as written; TestRanges runs the finished text of MUL, MULBY, SQR, ADD, SUB, SET
// and GET (up to its last reduction) on symbolic limbs, and products that depend on each other on random numbers. TWICE,
// MOV, FILL and SCAN have no such run: tests/field_test.c compares them with plain arithmetic, on a core with SVE2 or
// under qemu (make check-arm).
type sveField struct {
	name, legend string
	format       string // for the contracts; the extents below in words
	limbs        int
	small        bool    // for Neoverse N1
	neon         bool    // the lanes multiply in NEON (pairs384.go)
	paces        [4]pace // of products, squares, TWICE and STEP
	loose, fresh extent  // of any limb; of one that a product or a sum has left
	product      func(s *side, a, b factor) []*planned
	square       func(s *side, a factor) []*planned
	carry        func(s *side, x []*planned) []*planned // makes a difference fit for a square in general registers
}

// All elements are one place to the plan, so a unit reads its factors before it stores a result.
var operands = []any{"elements"}

// element loads the n limbs at an address, two in a register.
func (s *side) element(at *planned, n int, r extent) (x []*planned) {
	for range (n + 1) / 2 {
		x = append(x, &planned{extent: r, vector: true})
	}
	s.load("ldp q@, q@, [x@, #0]", x[0:2], operands, at)
	s.load("ldp q@, q@, [x@, #32]", x[2:4], operands, at)
	x[0].says("limbs 0 to 3 at @", at)
	x[2].says("limbs 4 to 7 at @", at)
	if n == 9 {
		s.load("ldr d@, [x@, #64]", x[4:], operands, at)
		x[4].says("limb 8 at @", at)
	}
	return x
}

// zip takes lane number lane of a and of b.
func (s *side) zip(lane int, a, b *planned) *planned {
	return s.op(pipeVector, true, a.or(b.extent), fmt.Sprintf("zip%d v@.2d, v@.2d, v@.2d", lane+1), a, b)
}

// together lays the elements at two addresses side by side in lanes, and apart stores them.
func (s *side) together(first, second *planned, n int, r extent) (x []*planned) {
	a, b := s.element(first, n, r), s.element(second, n, r)
	for k := range n {
		x = append(x, s.zip(k%2, a[k/2], b[k/2]))
	}
	return x
}

func (s *side) apart(x []*planned, first, second *planned) {
	for lane, to := range []*planned{first, second} {
		two := func(k int) *planned {
			return s.zip(lane, x[k], x[k+1]).after(fmt.Sprint("@ @ of lane ", lane), x[k], x[k+1])
		}
		for k := 0; k < 8; k += 4 {
			s.store(fmt.Sprintf("stp q@, q@, [x@, #%d]", 8*k), operands, two(k), two(k+2), to)
		}
		if len(x) == 9 {
			s.store("str d@, [x@, #64]", operands, s.zip(lane, x[8], x[8]).after(fmt.Sprint("@ of lane ", lane), x[8]), to)
		}
	}
}

// soon parks x. The limbs from number early on, which the first block of a product takes, come from their registers the
// first time. This is for speed alone.
func (s *side) soon(x []*planned, early int) factor {
	later, taken := s.park(x...), map[int]bool{}
	return func(i int) *planned {
		if i >= early && !taken[i] {
			taken[i] = true
			return x[i]
		}
		return later(i)
	}
}

func allWithin(x []*planned, r extent) []*planned {
	for _, limb := range x {
		limb.within(r)
	}
	return x
}

// The addresses of three products have places of their own in the frame: d, a and b of each, then the step and the code.
// They overlap framePair and frameConstants, which these fields do not use.
const framePlaces = framePair

func (field sveField) products(f *file) {
	places := field.places()
	ranges := []string{"Factors are loose, but a of MUL and MULBY may be a sum of two such. Results are fresh.", zAndV, legend, field.legend}
	if field.limbs == 6 {
		ranges = []string{"gen/four384.go and gen/pairs384.go explain the lanes, whose instructions carry remarks; the others are those of", "Lsingle384w and Lsquare384w, twice. PLAIN=1 go run ./gen DIR writes the parts of the lanes one after another."}
	}
	unit(f, "step=x30 d2=x6 a2=x7 b2=x8 n2=x9 test=w10 code2=w11 first=x12 second=x13 other=x14 step2=x15 pc2=x16", append([]string{
		fmt.Sprintf("MUL, MULBY and SQR. %d products run side by side, two in lanes and the rest in general registers. They follow one", places),
		"another in one instruction or in the next ones, as long as none has a factor at the result of another. A place that",
		"stays open repeats the product before. All factors are read before a result is stored, and results are stored in",
		"order. Those of one instruction need no check, since operands do not overlap in part (machine.h).",
		fmt.Sprintf("The places are d, a and b of each product, from sp + %d on, then step, by which b moves, and the code.", framePlaces),
		field.format}, ranges...)...)
	if code("MULBY") != code("MUL")+1 || code("SQR") != code("MUL")+2 || framePlaces+24*places+24 > frameDIT {
		panic("the codes of products are not in a row, or the frame is short")
	}
	f.let("mul", code("MUL"), "mulby", code("MULBY"), "sqr", code("SQR"), "field", field.name, "size", 8*field.limbs)
	place := func(k int) {
		f.op("str {d}, [sp, #%d]", framePlaces+24*k)
		f.op("stp {a}, {b}, [sp, #%d]", framePlaces+24*k+8)
	}
	asm(f, `
	LMUL{field}:
	LMULBY{field}:
	LSQR{field}:
		mov {step}, #{size}
		cmp {code}, #{mulby}            // SQR has b = a, MULBY keeps its b
		csel {b}, {a}, {b}, hi
		csel {step}, xzr, {step}, eq`)
	field.predicate(f)
	f.line("Lproduct%s:", field.name)
	place(0)
	f.let("places", places, "more", places-1)
	f.ops("cmp {n}, #{places}", "b.lo Lfew{field}")
	f.note("three of this instruction. d, a, b and n go with the last place: n counts the products from it on")
	f.op("sub {n}, {n}, #{more}")
	for k := 1; k < places; k++ {
		f.ops("add {d}, {d}, #{size}", "add {a}, {a}, #{size}", "add {b}, {b}, {step}")
		place(k)
	}
	asm(f, `
		cmp {code}, #{sqr}
		cset {other}, ne
		b Lplaced{field}
	Lfew{field}:`)
	counts := field.limbs == 6 // x19 counts the places that are taken
	if counts {
		f.op("mov x19, #1")
	}
	asm(f, `
		mov {first}, {d}                // fewer: each further place tries the next product, in d2, a2, b2, n2
		sub {other}, {a}, {b}           // zero while all have a = b, and so are squares`)
	for k := 1; k < places; k++ {
		f.let("k", k)
		asm(f, `
			add {d2}, {d}, #{size}
			add {a2}, {a}, #{size}
			add {b2}, {b}, {step}
			mov {code2}, {code}
			mov {step2}, {step}
			mov {pc2}, {pc}
			subs {n2}, {n}, #1
			b.ne Lcheck{field}_{k}
			ldr {op}, [{pc2}], #8           // this instruction has no more: the next one, if it is a product
			and {code2}, {w:op}, #255
			sub {test}, {code2}, #{mul}
			cmp {test}, #3
			b.hs Lplace{field}_{k}
			ubfx {d2}, {op}, #16, #16
			ubfx {a2}, {op}, #32, #16
			lsr {b2}, {op}, #48
			ubfx {n2}, {op}, #8, #8
			add {d2}, {mem}, {d2}, lsl #3
			add {a2}, {mem}, {a2}, lsl #3
			add {b2}, {mem}, {b2}, lsl #3
			mov {step2}, #{size}
			cmp {code2}, #{mulby}
			csel {b2}, {a2}, {b2}, hi
			csel {step2}, xzr, {step2}, eq
		Lcheck{field}_{k}:
			cmp {a2}, {first}               // eq if a2 or b2 is a result placed so far, first or d; #4 keeps eq
			ccmp {b2}, {first}, #4, ne`)
		if k == 3 {
			f.ops("ccmp {a2}, {second}, #4, ne", "ccmp {b2}, {second}, #4, ne")
		}
		asm(f, `
			ccmp {a2}, {d}, #4, ne
			ccmp {b2}, {d}, #4, ne
			b.eq Lplace{field}_{k}
			mov {d}, {d2}                   // taken
			mov {a}, {a2}
			mov {b}, {b2}
			mov {n}, {n2}
			mov {code}, {code2}
			mov {step}, {step2}
			mov {pc}, {pc2}
			sub {a2}, {a}, {b}
			orr {other}, {other}, {a2}`)
		if counts {
			f.op("add x19, x19, #1")
		}
		f.line("Lplace%s_%d:", field.name, k)
		place(k)
		if k == 1 && places == 4 {
			f.op("mov {second}, {d}")
		}
	}
	if counts {
		fewWords384(f)
	}
	f.line("Lplaced%s:", field.name)
	words(f, "st", []string{"{step}", "x5"}, "sp", framePlaces+24*places)
	f.op("cbz {other}, Lsquares{field}")
	if field.neon { // STEP calls them too
		f.ops("bl Lproducts{field}", "b Lproduct{field}_done")
		f.line("Lproducts%s:", field.name)
		f.op("str x30, [sp, #%d]", framePlaces+24*places+16)
		field.three(f, false)
		f.ops(fmt.Sprintf("ldr x30, [sp, #%d]", framePlaces+24*places+16), "ret")
	} else {
		field.three(f, false)
		f.op("b Lproduct{field}_done")
	}
	f.line("Lsquares%s:", field.name)
	field.three(f, true)
	f.line("Lproduct%s_done:", field.name)
	words(f, "ld", []string{"{d}", "{a}", "{b}", "{step}", "x5"}, "sp", framePlaces+24*(places-1))
	asm(f, `
		add {d}, {d}, #{size}
		add {a}, {a}, #{size}
		add {b}, {b}, {step}
		sub {n}, {n}, #1
		cbnz {n}, Lproduct{field}
		b Lnext{field}`)
}

const zAndV = "z3 and v3 are one register, of which the low 128 bits count; p0 has two lanes. adr on z is a sum with a shift."

// legend explains the remarks in plans.
const legend = "\n * Parts run interleaved, and a note stands above the first instruction of most. Beside an instruction stand its part and\n" +
	" * what it makes, or the term that it adds. a3 is limb 3 of a, &a its address, a' is a after a carry, a3↑ is a3 moved up.\n" +
	" * A column c has two sums (gen/twosums.go): lo(c) of the low halves of terms a3·b1, and hi(c) of the high halves of\n" +
	" * a3↑·b1, in lanes doubled and rounded. Its rest is lo(c) less hi(c) moved up. Word k is the rest of column k and the\n" +
	" * high sum of the column below, moved into place. A cut keeps the low bits of a value, and its carry is the value moved down.\n" +
	" * → names what is now complete, = gives another name, and [r] is the result of the instruction with the remark r.\n" +
	" * Names in remarks stand for values, also where they look like registers (d0, p0).\n" +
	" * PLAIN=1 go run ./gen DIR writes the parts one after another."

// three makes the products whose addresses are in the frame.
func (field sveField) three(f *file, square bool) {
	if field.limbs == 6 {
		fourWords(f, square)
		return
	}
	p, n := field.plan(), field.limbs
	p.pace = field.paces[oneIf(square)]
	p.order = fmt.Sprint("three", field.name, "-", oneIf(square))
	lanes, words := p.sides()
	place := func(k, operand int) *planned {
		x := &planned{address: true}
		p.load(fmt.Sprintf("ldr x@, [sp, #%d]", framePlaces+24*k+8*operand), []*planned{x}, nil)
		return x.called("&%c of product %d", "dab"[operand], k)
	}
	rangeOf := func(operand int) extent { // a of MUL may be what PLUS and MINUS leave
		if operand == 1 && !square {
			return field.wide()
		}
		return field.loose
	}
	times := func(s *side, a, b factor) []*planned { // the factor that is moved up has to be the narrow one
		if n == 8 {
			a, b = b, a
		}
		return field.product(s, a, b)
	}
	pair := func(operand, early int) factor {
		x := numbered("dab"[operand:operand+1], lanes.together(place(0, operand), place(1, operand), n, rangeOf(operand)))
		if n == 8 { // each limb is asked for once
			return func(i int) *planned { return x[i] }
		}
		return lanes.soon(x, early)
	}
	single := func(k, operand int) factor {
		at := place(k, operand)
		return func(i int) *planned {
			x := &planned{extent: rangeOf(operand)}
			p.load(fmt.Sprintf("ldr x@, [x@, #%d]", 8*i), []*planned{x}, operands, at)
			return x.called("%c%d", "dab"[operand], i)
		}
	}
	var two, third []*planned
	f.note("d = %s: the products 0 and 1 in lanes, product 2 in general registers (scalar)", map[bool]string{true: "a²", false: "a·b"}[square])
	p.heading("lanes: the factors")
	if square {
		a := pair(1, 0)
		p.heading("scalar: square 2")
		third = field.square(words, single(2, 1))
		p.heading("lanes: squares 0 and 1")
		two = field.square(lanes, a)
	} else {
		a, b := pair(1, 4), pair(2, 3)
		p.heading("scalar: product 2")
		third = times(words, single(2, 1), single(2, 2))
		p.heading("lanes: products 0 and 1")
		two = times(lanes, a, b)
	}
	p.heading("lanes: the results")
	lanes.apart(numbered("d", allWithin(two, field.fresh)), place(0, 0), place(1, 0))
	p.heading("scalar: the result")
	to := place(2, 0)
	for k, x := range numbered("d", allWithin(third, field.fresh)) {
		p.store(fmt.Sprintf("str x@, [x@, #%d]", 8*k), operands, x, to)
	}
	p.write(f)
}

// twiceInLanes is fastp_plane_double of formulas.c.
const twiceInLanes = `scalar: w = H - σ; scalar: e = w - t; scalar: ww = w*w; scalar: E = e*e
	G, T = (H - t - σ)*σ, t*t; F0 ~ G - ww; F = F0
	η, H = F0*η, F0*T; scalar: σ = G*E; scalar: t = F*F`

// twice is TWICE: fastp_plane_double of formulas.c on the pairs (η | H) and (σ | t) in the scratch. With w = H − σ and
// e = w − t, the lanes make (G | t²) = (e | t)·(σ | t) beside w² and e² in general registers. With F = G − w² they make
// (η | H) = (F | F)·(η | t²) beside σ = G·e² and t = F².
func (field sveField) twice(f *file) {
	n := field.limbs
	const etaH, sigmaT = 0, 1
	state := func() (p *plan, at [2]int) { // first in each of the three plans, so at the same offsets
		p = field.plan()
		return p, [2]int{p.room(16 * n), p.room(16 * n)}
	}
	element := func(p *plan, i int) *planned { // d[i]
		x := p.op(pipeWord, false, extent{}, fmt.Sprintf("add x@, {d}, #%d", 8*n*i))
		x.address = true
		return x.called("&d[%d]", i).called("&%c", []rune("σηtH")[i-4])
	}
	from, names := [2][2]int{etaH: {5, 7}, sigmaT: {4, 6}}, [2]string{etaH: "ηH", sigmaT: "σt"}
	unit(f, "field="+field.name, "TWICE: fastp_plane_double of formulas.c, on pairs of elements in the scratch. A pair has the names of its",
		"lanes: ηH is (η | H). With w = H − σ, e = w − t, G = e·σ, ww = w², F = G − ww, E = e² and T = t², a doubling sets",
		"η = F·η, H = F·T, σ = G·E and t = F².", field.format, "σ, η, t and H are d[4] to d[7], fresh before and after.", zAndV,
		legend, field.legend)
	f.line("LTWICE%s:", field.name)
	field.predicate(f)
	p, at := state()
	lanes, _ := p.sides()
	for i, e := range from {
		for k, x := range numbered(names[i], lanes.together(element(p, e[0]), element(p, e[1]), n, field.fresh)) {
			lanes.put(x, at[i]+16*k)
		}
	}
	p.write(f)

	f.line("\t.p2align 5\nLtwice%s:", field.name)
	p, at = state()
	p.pace = field.paces[2]
	p.order = "twice" + field.name
	lines := handOf(twiceInLanes)
	lanes, words := p.sides()
	cells := func(s *side, at int, name string) factor { // a limb in every 16 bytes
		return func(k int) *planned { return s.get(at+16*k, field.fresh).called("%s%d", name, k) }
	}
	low := func(at, k int, name string) *planned { // a limb into the first lane
		x := &planned{extent: field.fresh.or(between(0, 0)), vector: true}
		p.load(fmt.Sprintf("ldr d@, [{mem}, #%d]", at+16*k), []*planned{x}, words.places(at+16*k))
		return x.called("%s%d", name, k)
	}
	ww, gF := p.room(16*n), p.room(16*n) // w², and (G | F)
	f.note("One doubling. From x28 on, with limb k 16k bytes further: ηH at %d, σt at %d, ww at %d, GT and GF at %d",
		at[etaH], at[sigmaT], ww, gF)
	p.heading(lines.next("w, e", "w e"))
	H, sigma, t := cells(words, at[etaH]+8, "H"), cells(words, at[sigmaT], "σ"), cells(words, at[sigmaT]+8, "t")
	w, e := make([]*planned, n), make([]*planned, n)
	for k := range n {
		w[k] = words.sub(H(k), sigma(k)).called("w%d", k)
		e[k] = words.sub(w[k], t(k)).called("e%d", k)
	}
	carry := func(s *side, name string, x []*planned) []*planned {
		if y := field.carry(s, x); y[0] != x[0] {
			return numbered(name, y)
		}
		return x
	}
	parkedE, parkedW := words.park(carry(words, "e'", e)...), words.park(carry(words, "w'", w)...)
	p.heading(lines.next("ww", "ww"))
	for k, x := range numbered("ww", allWithin(field.square(words, parkedW), field.fresh)) {
		words.put(x, ww+16*k)
	}
	p.heading(lines.next("E", "E"))
	ee := words.park(numbered("E", field.square(words, parkedE))...)

	p.heading(lines.next("GT", "G"))
	x, y := make([]*planned, n), make([]*planned, n)
	for k := n - 1; k >= 0; k-- { // (e | t); the second lane of the differences is not kept
		b := cells(lanes, at[sigmaT], "σt")(k)
		x[k] = lanes.sub(lanes.sub(low(at[etaH]+8, k, "H"), low(at[sigmaT]+8, k, "t")), b)
		x[k] = lanes.second(x[k], b).called("et%d", k)
	}
	g := numbered("GT", allWithin(field.product(lanes, lanes.soon(x, 4), cells(lanes, at[sigmaT], "σt")), field.fresh))
	for k := range n {
		lanes.put(g[k], gF+16*k)
	}
	p.heading(lines.next("F", "F0 F") + ", in both lanes; it takes the place of T beside G")
	for k := n - 1; k >= 0; k-- {
		y[k] = lanes.sub(g[k], low(ww, k, "ww"))
		y[k] = lanes.zip(0, y[k], y[k]).called("FF%d", k)
		x[k] = lanes.second(cells(lanes, at[etaH], "ηH")(k), g[k]).called("ηT%d", k)
	}
	a, b := lanes.soon(y, 4), lanes.soon(x, 4-oneIf(n == 9))
	carried := carry(lanes, "FF'", y)
	for k, limb := range carried {
		p.store(fmt.Sprintf("str d@, [{mem}, #%d]", gF+16*k+8), words.places(gF+16*k+8), limb)
		p.list[len(p.list)-1].remark += fmt.Sprint(", one lane, as F", k)
	}
	p.heading(lines.next("ηH", "η"))
	for k, limb := range numbered("ηH", allWithin(field.product(lanes, a, b), field.fresh)) {
		lanes.put(limb, at[etaH]+16*k)
	}
	p.heading(lines.next("σ", "σ"))
	for k, limb := range numbered("σ", allWithin(field.product(words, cells(words, gF, "G"), ee), field.fresh)) {
		words.put(limb, at[sigmaT]+16*k)
	}
	p.heading(lines.next("t", "t"))
	F := func(k int) *planned { return words.get(gF+16*k+8, carried[k].extent).called("F%d", k) }
	for k, limb := range numbered("t", allWithin(field.square(words, F), field.fresh)) {
		words.put(limb, at[sigmaT]+16*k+8)
	}
	lines.done()
	p.write(f)
	f.ops("sub {n}, {n}, #1", "cbnz {n}, Ltwice{field}")

	p, at = state()
	lanes, _ = p.sides()
	for i, e := range from {
		var x []*planned
		for k := range n {
			x = append(x, lanes.get(at[i]+16*k, field.fresh))
		}
		lanes.apart(numbered(names[i], x), element(p, e[0]), element(p, e[1]))
	}
	p.write(f)
	if !field.neon || field.small { // words384 goes on below
		f.op("b Lnext{field}")
	}
}

// wide is the range of a in MUL: what PLUS and MINUS leave, and the sums of three in stepPairs.
func (field sveField) wide() extent {
	k := int64(2 + oneIf(field.neon))
	return field.loose.times(between(-k, k))
}

// places is the number of products that run side by side.
func (field sveField) places() int { return 3 + oneIf(field.neon && !field.small) }

func (field sveField) plan() *plan { return &plan{neon: field.neon, small: field.small} }

// predicate sets p0 for mla.
func (field sveField) predicate(f *file) {
	if !field.neon {
		f.op("ptrue p0.d, vl2")
	}
}

// open is PLUS and MINUS.
func (field sveField) open(f *file) {
	unit(f, "field="+field.name, "PLUS and MINUS, limb by limb. On P-384 a difference of fresh elements is loose, so LESS is MINUS.")
	f.line("LPLUS%s:", field.name)
	f.ops(fmt.Sprintf("cmp {code}, #%d", code("PLUS")), "b.ne Lminus{field}")
	for _, op := range [][2]string{{"plus", "add"}, {"minus", "sub"}} {
		each(f, op[0], field.name, func() {
			vectors(f, "ld", 0, field.limbs, "{a}", 8*field.limbs)
			vectors(f, "ld", 16, field.limbs, "{b}", 8*field.limbs)
			for i := range (field.limbs + 1) / 2 {
				f.op("%s %s, %[2]s, %s", op[1], v2(i), v2(16+i))
			}
			vectors(f, "st", 0, field.limbs, "{d}", 8*field.limbs)
		})
	}
}

// negateWords is negateLanes for limbs of a word.
func negateWords(f *file, limbs int) {
	f.op("dup v5.2d, {mask}")
	vectors(f, "ld", 0, limbs, "{a}", 0)
	for i := range (limbs + 1) / 2 {
		f.op("eor %s, %[1]s, v5.16b", v16(i))
		f.op("sub %s, %[1]s, v5.2d", v2(i))
	}
	vectors(f, "st", 0, limbs, "{a}", 8*limbs)
}
