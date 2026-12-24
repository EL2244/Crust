package main

import (
	"slices"

	. "github.com/mmcloughlin/avo/reg"
)

// chordUnit ends chords of c/formulas.c: t = W·(x1 + x2), X = m² − t and N = m·(2X − t) − C·(n1 + n2). t waits in the
// place of x2, and C·(n1 + n2) in that of n2.
func (p *ifmaField) chordUnit(f *file) {
	x1, slope, W, n1, x2, n2, C := RDI, RSI, RDX, R9, R10, R12, R13
	m := slices.Clone(p.masks)
	m.set(f)
	g := newGraph()
	get := func(name string, base Register, r func(k int) ranges) element {
		return p.each(func(k int) *value { return g.load(plane(base, k), r(k)).as("%s[%d]", name, k) })
	}
	put := func(name string, base Register, e element) {
		within(e, p.allFresh)
		for _, k := range p.order {
			g.store(e[k], plane(base, k)).as("%s[%d]", name, k)
		}
	}
	both := func(op func(a, b *value) *value, a, b element) element {
		return p.each(func(k int) *value { return op(a[k], b[k]) })
	}
	by := func(base Register, b func() element) element { // the product with W or C
		g.emit(f, &m)
		unit := f.unit
		f.unit += "_" + base.Asm()
		factors(f, base, p.limbs(), p.a)
		f.unit = unit
		a := p.each(func(k int) *value { return g.arrives(p.a+k, p.allFresh(k)) })
		return p.carry(g, p.call(g, f, &m, a, p.raised(g, b()), p.plain), p.plain)
	}
	f.label("block")
	put("t", x2, by(W, func() element { return both(g.add, get("x1", x1, p.allFresh), get("x2", x2, p.allFresh)) }))
	mm := get("m", slope, p.allFresh)
	factor := mm
	if !p.squares {
		factor = p.raised(g, mm)
	}
	c := p.call(g, f, &m, mm, factor, p.above)
	t := get("t", x2, p.allFresh)
	x := p.carrySum(g, both(g.sub, c, t))
	put("X", x1, x)
	put("Cr", n2, by(C, func() element { return both(g.add, get("n1", n1, p.allLoose), get("n2", n2, p.allLoose)) }))
	x, t = get("X", x1, p.allFresh), get("t", x2, p.allFresh)
	c = p.call(g, f, &m, get("m", slope, p.allFresh), p.raised(g, both(g.add, x, both(g.sub, x, t))), p.above)
	put("N", n1, p.carrySum(g, both(g.sub, c, get("Cr", n2, p.allFresh))))
	g.emit(f, &m)
	for _, r := range []Register{x1, slope, n1, x2, n2} {
		f.ADDQ(width(), r)
	}
	f.ADDQ(RBX, W)
	f.ADDQ(RBX, C)
	f.SUBQ(imm8(lanes), RCX)
	f.CMPQ(RCX, imm8(lanes))
	f.JAE(f.to("block"))
}

// chordOperands reads the second word.
func chordOperands(f *file) {
	fetch(f, ptr(pc), instruction)
	f.ADDQ(imm8(8), pc)
	for i, r := range []GPPhysical{R9, R10, R12, R13} {
		operand(f, 16*i, r)
		f.LEAQ(ptr(R14).Idx(r, 8), r)
	}
}
