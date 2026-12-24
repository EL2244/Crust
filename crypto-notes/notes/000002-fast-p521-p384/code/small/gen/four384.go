package main

import (
	"fmt"
	"strings"
)

// Products of words384, four at a time: two in NEON, as in pairs384.go, beside two in words. The elements stay whole
// words. What the lanes keep in the scratch lies across two words each (see columns384), since x28 is moved by four bytes.
// Extents bound the lanes; TestWords384 follows the routines in words; tests/field_test.c runs the whole at its ends.
var four384 = sveField{name: "384w", limbs: 6, neon: true, format: "An element is a residue below p in six words.",
	paces: [4]pace{{3, 3, 48, 48, 3, 4}, {3, 3, 96, 48, 3, 4}}}

// limbsOf loads two elements and cuts them at the bits 48i. Bits above the limbs are left for pieces to drop.
func (s *side) limbsOf(first, second string) factor {
	var w, x []*planned
	for _, at := range []string{first, second} {
		q := []*planned{{vector: true}, {vector: true}, {vector: true}}
		s.load(fmt.Sprintf("ldp q@, q@, [%s]", at), q[:2], operands)
		s.load(fmt.Sprintf("ldr q@, [%s, #32]", at), q[2:], operands)
		w = append(w, q...)
	}
	for k := 0; k < 6; k += 3 {
		word := func(i int) *planned { return s.zip((k+i)%2, w[(k+i)/2], w[3+(k+i)/2]) }
		a, b, c := word(0), word(1), word(2)
		x = append(x, a, s.insert(s.down(a, 48), b, 16), s.insert(s.down(b, 32), c, 32), s.down(c, 16))
	}
	return func(i int) *planned { return x[i] }
}

// down moves a down without its sign, and insert puts b above the low n bits of a.
func (s *side) down(a *planned, n int) *planned {
	return s.op(pipeShift, true, extent{}, fmt.Sprintf("ushr v@.2d, v@.2d, #%d", n), a)
}

func (s *side) insert(a, b *planned, n int) *planned {
	return s.change(pipeShift, extent{}, fmt.Sprintf("sli v@.2d, v@.2d, #%d", n), a, b)
}

// wordsOf carries the limbs to W + t·2^384, with six words W and t in [−1, 1], and stores both residues. The limbs are
// within 2^44 of [0, 2^48), so W < 2^381 if t = 1, and W ≥ 2^384 − 2^381 if t = −1. W + (t + 1)·δ carries just if t = 0
// and W ≥ p, and is then the residue. Otherwise that is δ less, which is p more modulo 2^384.
func (s *side) wordsOf(x []*planned) {
	s.note("words: W, and (t + 1)·δ in three words")
	x[0].within(between(0, 1<<48-1))
	for k := 2; k < 8; k++ {
		x[k] = s.addDown(x[k].called("limb %d", k), x[k-1], 48)
	}
	x[7].within(between(-1<<45, 1<<48+1<<45))
	t := s.op(pipeShift, true, between(-1, 1), "sshr v@.2d, v@.2d, #48", x[7])
	t = s.add(t, s.ones(1))
	up := s.shl(t, 32)
	low := s.sub(t, up)
	in := []*planned{low, s.addDown(up, low, 63), t}
	for k := 0; k < 8; k += 4 {
		in = append(in, s.insert(x[k], x[k+1], 48), s.insert(s.down(x[k+1], 16), x[k+2], 32), s.insert(s.down(x[k+2], 32), x[k+3], 16))
	}
	r := xs(10, 13) // the product in words waits below
	var text []string
	end := &file{print: func(_ *file, op string) string { text = append(text, op); return "" }, parts: new(parts)}
	for lane := range 2 {
		for i := range in {
			end.op("umov %s, v@.d[%d]", r[i], lane)
		}
		chain(end, "add", r[3:9], r[3:9], []string{r[0], r[1], r[2], "xzr", "xzr", "xzr"})
		addP384(end, r[3:9], r[9:], "xzr", "unless the sum has carried")
		end.op("ldr x2, [sp, #%d]", framePlaces+24*lane)
		words(end, "st", r[3:9], "x2", 0)
	}
	for i := range text {
		text[i], _, _ = strings.Cut(text[i], " // ")
	}
	s.plan.add(&instr{text: strings.Join(text, "\n\t"), pipe: pipeStore, in: append(in, in...), places: operands, remark: "the residues"})
}

// fourWords writes the two streams, which share no register, in turns.
func fourWords(f *file, square bool) {
	p := four384.plan()
	p.pace = four384.paces[oneIf(square)]
	p.room(16) // the four bytes
	lanes, _ := p.sides()
	p.heading("lanes: products 0 and 1")
	a := lanes.limbsOf("x0", "x3")
	b := a
	if !square {
		b = lanes.limbsOf("x1", "x30")
	}
	lanes.wordsOf(lanes.pairs384(a, b, square))
	vector, scalar := &file{print: f.print, names: f.names}, &file{print: f.print, names: map[string]string{"a": "x2", "b": "x2"}}
	p.write(vector)
	require(p.scratch < fourRoom, "the products need more room")
	for k := 2; k < 4; k++ {
		scalar.op("ldr x2, [sp, #%d]", framePlaces+24*k+8)
		if square {
			squareWords384(scalar)
		} else {
			words(scalar, "ld", words384.a, "x2", 0)
			scalar.op("ldr x2, [sp, #%d]", framePlaces+24*k+16)
			words(scalar, "ld", words384.by, "x2", 0)
			rowWords384(scalar, words384.t, words384.a, words384.by[0], 0, true, words384.u)
			rowsWords384(scalar)
		}
		reduceWords384(scalar)

		if k == 2 { // it waits until all factors are read
			words(scalar, "st", words384.t[:6], "sp", frameColumns+16)
		}
	}
	f.ops(fmt.Sprintf("stp x0, x1, [sp, #%d]", frameKept), fmt.Sprintf("stp x3, x30, [sp, #%d]", frameKept+16))
	f.ops(fmt.Sprintf("ldp x0, x1, [sp, #%d]", framePlaces+8), fmt.Sprintf("ldp x3, x30, [sp, #%d]", framePlaces+32), "add {mem}, {mem}, #4")
	lines := func(g *file) []string { return strings.SplitAfter(g.String(), "\n") }
	v, w := lines(vector), lines(scalar)
	n := 0
	for !strings.Contains(v[n], "umov") {
		n++
	}
	span := n * 90 / 100
	for i, k := 0, 0; i < len(v); i++ {
		for ; k < len(w) && (i >= span || k*span <= i*len(w)); k++ {
			f.written.WriteString(w[k])
		}
		f.written.WriteString(v[i])
	}
	words(f, "ld", words384.y, "sp", frameColumns+16)
	f.op("ldr x2, [sp, #%d]", framePlaces+48)
	words(f, "st", words384.y, "x2", 0)
	f.op("ldr x2, [sp, #%d]", framePlaces+72)
	words(f, "st", words384.t[:6], "x2", 0)
	f.ops("sub {mem}, {mem}, #4", fmt.Sprintf("ldp x0, x1, [sp, #%d]", frameKept), fmt.Sprintf("ldp x3, x30, [sp, #%d]", frameKept+16))
}

const fourRoom = 320                // bytes of the scratch
const frameKept = framePlaces + 128 // x0, x1, x3 and x30, which fourWords uses for addresses

// fewWords384 makes up to three products in words alone, which is as quick.
func fewWords384(f *file) {
	f.ops("cmp x19, #3", "b.hi Lplaced384w")
	words(f, "st", []string{"{step}", "x5"}, "sp", framePlaces+24*4)
	f.op("str x19, [sp, #%d]", frameKept)
	for k := range 3 {
		f.let("k", k)
		words(f, "ld", []string{"{d}", "{a}", "{b}"}, "sp", framePlaces+24*k)
		asm(f, `
			cmp {a}, {b}
			b.eq Lfew384w_square{k}
			bl Lsingle384w
			b Lfew384w_made{k}
		Lfew384w_square{k}:
			bl Lsquare384w
		Lfew384w_made{k}:`)
		if k < 2 {
			f.ops(fmt.Sprintf("ldr x19, [sp, #%d]", frameKept), fmt.Sprintf("cmp x19, #%d", k+1), "b.eq Lproduct384w_done")
		}
	}
	f.op("b Lproduct384w_done")
}
