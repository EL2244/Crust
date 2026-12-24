package main

import (
	"fmt"
	"slices"
	"strings"
)

// A room holds a pair of elements, limb k of both 16k bytes from its start, among the scratch elements at x0.
type room struct {
	*plan
	at   int
	name string
}

func (r room) places(k, lane, words int) (list []any) {
	for i := range words {
		list = append(list, [2]any{"room", r.at + 16*k + 8*(lane+i)})
	}
	return list
}

func (r room) read(width string, k, lane, words int, e extent) *planned {
	x := &planned{extent: e, vector: width != "x"}
	r.load(fmt.Sprintf("ldr %s@, [{d}, #%d]", width, r.at+16*k+8*lane), []*planned{x}, r.places(k, lane, words))
	return x.called("%s%d", r.name, k)
}

// pair reads both lanes, word one lane into a general register, and low one lane into the first, beside zero.
func (r room) pair(e extent) factor { return func(k int) *planned { return r.read("q", k, 0, 2, e) } }
func (r room) word(lane int, e extent) factor {
	return func(k int) *planned { return r.read("x", k, lane, 1, e) }
}
func (r room) low(lane int, e extent) factor {
	return func(k int) *planned { return r.read("d", k, lane, 1, e.or(between(0, 0))) }
}
func (r room) setPair(x []*planned) {
	for k, v := range x {
		r.store(fmt.Sprintf("str q@, [{d}, #%d]", r.at+16*k), r.places(k, 0, 2), v)
	}
}
func (r room) setWord(lane int, x []*planned) {
	for k, v := range x {
		r.store(fmt.Sprintf("str x@, [{d}, #%d]", r.at+16*k+8*lane), r.places(k, lane, 1), v)
	}
}
func (r room) setBoth(x []*planned) {
	for k, v := range x {
		r.store(fmt.Sprintf("stp x@, x@, [{d}, #%d]", r.at+16*k), r.places(k, 0, 2), v, v)
	}
}

// carry384 cuts each limb to 48 bits and adds the carry of the one below; that of limb 7 is folded, as in ADD.
func (s *side) carry384(x []*planned) (limbs []*planned) {
	s.note("carry")
	defer s.resume()
	t := s.op(pipeShift, true, x[7].down(48), "sshr v@.2d, v@.2d, #48", x[7])
	zt := s.shl(t, 32)
	for k := range 8 {
		limb := s.op(pipeVector, true, between(0, 1<<48-1), "and v@.16b, v@.16b, v@.16b", x[k], s.ones(48))
		switch k {
		case 0:
			limb = s.add(limb, s.sub(t, zt))
		case 2:
			limb = s.addDown(s.add(limb, s.add(t, zt)), x[1], 48)
		default:
			limb = s.addDown(limb, x[k-1], 48)
		}
		limbs = append(limbs, limb)
	}
	return limbs
}

// stepInThrees is fastp_step of formulas.c in six rounds. h is twice the h of fastp_step, so hh is twice its I; q is
// twice its d·I, and K its last k.
const stepInThrees = `h = 2*b - 2*X; H ~ b + 2*X
	me, ne, hh = m*e, n*e, h*h; N = w - me; r = ne - N
	Hhh, d, rr = H*hh, N*h, r*r; E = rr - Hhh
	rE, q, EE = E*r, d*hh, E*E; j ~ rE + q; K = j + rE
	jN, z, EEE = j*N, z*EE, E*EE; J ~ EE + 2*jN
	w, e, D = J*K, e*EEE, K*d
	xz, b = x*z, v*z; X = xz + D`

// byHand has the lines of a unit whose code is placed by hand. They head its parts, in their order. "scalar:" marks those
// in general registers beside vectors. Tests compare the results of lines and code; signs and marks are remarks.
type byHand []formulaLine

func handOf(text string) byHand {
	lines := formulas(text)
	for _, l := range lines {
		l.knows("scalar")
	}
	return lines
}

// next takes the lines that begin with these names.
func (h *byHand) next(tag, names string) string {
	var text []string
	for _, name := range strings.Fields(names) {
		require(len(*h) > 0 && (*h)[0].names[0] == name, "not the turn of "+name)
		l := (*h)[0]
		text, *h = append(text, strings.Repeat("scalar ", len(l.hints))+l.text), (*h)[1:]
	}
	return tag + ": " + strings.Join(text, "; ")
}
func (h byHand) done() { require(len(h) == 0, "lines are left") }

// inCalls writes lines for units that call their products. round gets those of a line as "d a b", and sum the names
// behind the first one by one, with their signs.
func inCalls(text string, round func(products ...string), sum func(to string, carry bool, first string, terms ...string)) {
	for _, l := range formulas(text) {
		l.knows()
		var products, terms []string
		for i, to := range l.names {
			for _, t := range l.terms(i) {
				if t.a == nil {
					require(t.call == "" && t.c != 0, "cannot write "+l.text)
					terms = append(terms, slices.Repeat([]string{"+-"[oneIf(t.c < 0):][:1] + t.name}, max(t.c, -t.c))...)
					continue
				}
				plain := func(x []monomial) bool { return len(x) == 1 && x[0].c == 1 && x[0].a == nil && x[0].call == "" }
				require(t.c == 1 && plain(t.a) && plain(t.b), "cannot write "+l.text)
				products = append(products, to+" "+t.a[0].name+" "+t.b[0].name)
			}
		}
		if terms == nil && len(products) == len(l.names) && l.sign == "=" {
			round(products...)
			continue
		}
		require(products == nil && len(l.names) == 1 && l.sign != ":=" && terms[0][0] == '+', "cannot write "+l.text)
		sum(l.names[0], l.sign == "=", terms[0][1:], terms[1:]...)
	}
}

// stepInLanes has the same rounds, two products in lanes beside one in general registers. The first factor in lanes may
// be a sum, so no carry stands between one round and the next.
const stepInLanes = `H, h = b + 2*X, 2*b - 2*X
	scalar: hh = h*h; me, ne = m*e, n*e; N0 ~ w - me; N, r = N0, ne - N0
	scalar: rr = r*r; Hhh, d = H*hh, N0*h; E0 ~ rr - Hhh; E = E0
	scalar: EE = E*E; rE, q = E0*r, d*hh; j ~ rE + q; K = j + rE
	scalar: EEE = E*EE; jN, z = j*N, z*EE; J ~ EE + 2*jN
	w, D = J*K, d*K; scalar: e = e*EEE
	xz, b = x*z, v*z; X ~ xz + D`

func (field sveField) step(f *file) {
	n, size, fresh := field.limbs, 8*field.limbs, field.fresh
	const frameD, frameApart = framePlaces, framePlaces + 8
	var p *plan
	var lanes, words *side
	var Hh, hhEE, Nr, rrEEE, Ed, Z, e, W, Xb room
	begin := func() {
		p = new(plan)
		lanes, words = p.sides()
		for i, r := range []*room{&e, &hhEE, &Nr, &rrEEE, &Ed, &Z, &Hh, &W, &Xb} {
			*r = room{p, 2*size*i + oneIf(i >= 7)*6*size, []string{"e", "hhEE", "Nr", "rrEEE", "Ed", "jNz", "Hh", "wD", "Xb"}[i]}
		}
	}
	terms := func(k int) extent { // of fresh limbs
		sum := fresh
		for range k - 1 {
			sum = sum.plus(fresh)
		}
		return sum.or(fresh)
	}
	address := func(text string, in ...*planned) *planned {
		x := p.op(pipeWord, false, extent{}, text, in...)
		x.address = true
		return x
	}
	fromFrame := func(at int) *planned {
		x := &planned{address: true}
		p.load(fmt.Sprintf("ldr x@, [sp, #%d]", at), []*planned{x}, nil)
		return x
	}
	element := func(i int) *planned { return address(fmt.Sprintf("add x@, x@, #%d", size*i), fromFrame(frameD)) }
	each := func(limb factor) []*planned { return fromTop(n, limb) }
	carry := func(x []*planned) []*planned {
		if n == 8 {
			return allWithin(lanes.carry384(x), fresh)
		}
		return allWithin(lanes.carry521(x), fresh)
	}
	const early = 4
	soon := func(x []*planned, early int) factor {
		if n == 8 { // each limb is asked for once
			early = 0
		}
		return lanes.soon(x, early)
	}
	times := func(wide, tight factor) []*planned { // the factor that is moved up has to be fresh
		if n == 8 {
			wide, tight = tight, wide
		}
		return allWithin(field.product(lanes, wide, tight), fresh)
	}

	unit(f, "field="+field.name, "STEP: fastp_step of formulas.c, on pairs of elements in rooms among the scratch elements (gen/svestep.go).",
		"x0 is d moved up to a multiple of 16, x1 runs along the columns.", field.format, zAndV, legend, field.legend)
	f.let("size", size, "frameD", frameD)
	asm(f, `
	LSTEP{field}:
		ptrue p0.d, vl2
		sub {b}, {b}, {a}
		stp {d}, {b}, [sp, #{frameD}]
		sub x5, {n}, #1
		mov x6, #{size}
		madd {a}, x5, x6, {a}
		add {d}, {d}, #15
		and {d}, {d}, #-16`)
	begin()
	Z.setPair(lanes.together(element(15), element(15), n, fresh))
	e.setPair(lanes.together(element(16), element(16), n, fresh))
	W.setPair(lanes.together(element(18), element(18), n, fresh))
	Xb.setPair(lanes.together(element(17), element(19), n, fresh))
	p.write(f)

	f.line("\t.p2align 5\nLstep%s:", field.name)
	begin()
	p.pace = field.paces[3]
	lines := handOf(stepInLanes)
	p.heading(lines.next("Hh", "H"))
	Hh.setPair(carry(each(func(k int) *planned {
		x := Xb.pair(terms(2))(k)
		X, b := lanes.zip(0, x, x), lanes.zip(1, x, x)
		b.extent = fresh
		h := lanes.sub(b, X)
		return lanes.second(lanes.addUp(b, X, 1), lanes.add(h, h))
	})))
	p.heading(lines.next("hh", "hh"))
	hhEE.setWord(0, allWithin(field.square(words, Hh.word(1, fresh)), fresh))
	p.heading(lines.next("0", "me"))
	column := address("add x@, {a}, x@", fromFrame(frameApart))
	c := times(soon(lanes.together(address(fmt.Sprintf("add x@, x@, #%d", size), column), column, n, field.loose), 4), e.pair(fresh))
	p.heading(lines.next("Nr", "N0 N"))
	N := each(func(k int) *planned { return lanes.sub(W.pair(fresh)(k), c[k]) })
	wide := soon(each(func(k int) *planned { return lanes.zip(0, Hh.pair(fresh)(k), N[k]) }), early)
	Nr.setPair(carry(each(func(k int) *planned { return lanes.second(N[k], lanes.sub(c[k], lanes.zip(0, N[k], N[k]))) })))
	p.heading(lines.next("rr", "rr"))
	rrEEE.setWord(0, allWithin(field.square(words, Nr.word(1, fresh)), fresh))
	p.heading(lines.next("1", "Hhh"))
	c = times(wide, soon(each(func(k int) *planned { return lanes.second(hhEE.low(0, fresh)(k), Hh.pair(fresh)(k)) }), 3))
	p.heading(lines.next("Ed", "E0 E"))
	x := each(func(k int) *planned { return lanes.second(lanes.sub(rrEEE.low(0, fresh)(k), c[k]), c[k]) })
	wide = soon(x, early)
	Ed.setPair(carry(x))
	p.heading(lines.next("EE", "EE"))
	hhEE.setWord(1, allWithin(field.square(words, Ed.word(0, fresh)), fresh))
	p.heading(lines.next("2", "rE"))
	c = times(wide, soon(each(func(k int) *planned { return lanes.zip(0, Nr.low(1, fresh)(k), hhEE.low(0, fresh)(k)) }), 3))
	p.heading(lines.next("jK", "j K"))
	j := each(func(k int) *planned { return lanes.add(lanes.zip(0, c[k], c[k]), lanes.zip(1, c[k], c[k])) })
	wide = soon(each(func(k int) *planned { return lanes.second(j[k], Z.pair(fresh)(k)) }), early)
	K := lanes.park(carry(each(func(k int) *planned { return lanes.add(j[k], lanes.zip(0, c[k], c[k])) }))...)
	p.heading(lines.next("EEE", "EEE"))
	rrEEE.setWord(1, allWithin(field.product(words, Ed.word(0, fresh), hhEE.word(1, fresh)), fresh))
	p.heading(lines.next("3", "jN"))
	c = times(wide, soon(each(func(k int) *planned { return lanes.zip(0, Nr.pair(fresh)(k), hhEE.low(1, fresh)(k)) }), 3))
	Z.setPair(c)
	zz := lanes.park(each(func(k int) *planned { return lanes.zip(1, c[k], c[k]) })...)
	p.heading(lines.next("4", "J w"))
	W.setPair(times(soon(each(func(k int) *planned {
		return lanes.second(lanes.addUp(hhEE.low(1, fresh)(k), c[k], 1), Ed.pair(fresh)(k))
	}), 4), K))
	p.heading(lines.next("e", "e"))
	e.setBoth(allWithin(field.product(words, e.word(0, fresh), rrEEE.word(1, fresh)), fresh))
	p.heading(lines.next("5", "xz"))
	c = times(soon(lanes.together(address("add x@, {a}, #0"), address(fmt.Sprintf("sub x@, {a}, #%d", size)), n, field.loose), 4), zz)
	p.heading(lines.next("Xb", "X"))
	Xb.setPair(each(func(k int) *planned { return lanes.add(c[k], W.low(1, fresh)(k)) }))
	lines.done()
	p.write(f)
	f.ops("sub {a}, {a}, #{size}", "sub {n}, {n}, #1", "cbnz {n}, Lstep{field}")

	begin()
	lanes.apart(each(func(k int) *planned { return lanes.zip(1, Z.pair(fresh)(k), e.pair(fresh)(k)) }), element(15), element(16))
	lanes.apart(carry(each(Xb.pair(terms(2)))), element(17), element(19))
	lanes.apart(each(W.pair(fresh)), element(18), element(20))
	p.write(f)
	f.op("b Lnext{field}")
}
