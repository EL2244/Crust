package main

import (
	"cmp"
	"fmt"
	"go/types"
	"log"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The units of the field "ifma" work on four elements at a time, limb k of each in one register (chapter 10). planes.go
// has the layout. One product serves mul, double and steps; it is written as a graph (graph.go), and each call is
// checked on the ranges of its own factors.
//
// IFMA multiplies numbers without sign, so differences of limbs are kept from being negative by adding p or zero in
// some form. Among these forms a unit of limb k is the weight of the limb above, 2^48 or 2^width521(k).
//
//	bias, negation   a multiple of p, added to an element from which another is taken
//	stairs           zero, as units on some limbs that are taken off the limbs above; under the second factor on P-521
//	raise, lift      stairs and bias for the result of a product, which brings them along (offsets)
//	starts           the constants with which the sums of a product begin. They make up for raise and lift, and keep
//	                 what is carried from being negative.
//	seeds            the constants of a product that differ from caller to caller, in a table at AX
//
// The numbers of units and the ranges of states in ifma384.go and ifma521.go need no argument: the forms are zero modulo
// p for any number, and the generator stops (within, natural) if a limb could be negative or leave its range.
type ifmaField struct {
	name         string
	limbs        int
	fresh, loose func(k int) span      // limb k as a product or a sum leaves it, and of any element
	multiple     func(n int64) []int64 // of p, from which about n units can be taken in each limb
	negation     []int64               // the multiple from which scan subtracts; bias in planes.go
	carrySum     func(g *graph, c element) element

	a, b    int     // the first registers of the factors of the product
	order   []int   // in which limbs are taken between products
	masks   maskSet // that the product needs
	product func(g *graph, a, b element, o offsets) element
	carry   func(g *graph, c element, o offsets) element // what is left to the caller
	stairs  func(r func(k int) span) []int64             // a form of zero that the second factor needs, if any
	results map[int][]int                                // the registers of the product, by the number of lanes
	gives   string                                       // what the product returns, for its heading

	shape string // of the product as shared has written it

	plain offsets // of mul
	twice twiceOffsets
	step  [5]offsets
	slack [4]int64 // how far the state of steps lies above fresh
}

// offsets are what a product adds for nothing, in each lane. raise puts units on each limb of the result, and takes them
// off the limb above. lift·p is added before the carry (P-521).
type offsets struct {
	raise [4][11]int64
	lift  [4]int64
}

// width is the number of lanes that the vector code has: four, or eight while write makes wide. Graphs follow four
// lanes. With eight, all are treated alike.
var width = 4

func (p *ifmaField) write() {
	p.results = map[int][]int{}
	for k := range p.limbs {
		if p.negation[k] < p.fresh(k).hi || p.negation[k] > p.loose(k).hi || p.fresh(k).hi+slices.Max(p.slack[:]) > p.loose(k).hi {
			log.Fatalf("P-%s: scan or steps leave limb %d beyond loose", p.name, k)
		}
	}
	p.shared("mul, double and steps call it.")
	p.mul("mul")
	p.double()
	p.steps()
	p.sum()
	p.move()
	p.scan()
	width = 8
	p.shared("wide calls it.")
	p.mul("wide")
	width = 4
}

func (p *ifmaField) allFresh(k int) ranges { return same(p.fresh(k).lo, p.fresh(k).hi) }
func (p *ifmaField) allLoose(k int) ranges { return same(p.loose(k).lo, p.loose(k).hi) }

// each makes an element limb by limb.
func (p *ifmaField) each(limb func(k int) *value) element {
	e := make(element, p.limbs)
	for _, k := range p.order {
		e[k] = limb(k)
	}
	return e
}

// bias is the least multiple of p from which most(k) can be taken in limb k.
func (p *ifmaField) bias(most func(k int) int64) []int64 {
	for n := int64(0); ; n++ {
		m := p.multiple(n)
		if n == 0 {
			clear(m)
		}
		if !slices.ContainsFunc(p.order, func(k int) bool { return m[k] < most(k) }) {
			return m
		}
	}
}

// secondFactor makes a second factor of b, which may be negative.
func (p *ifmaField) secondFactor(g *graph, b element) element {
	var by [4][]int64
	for l := range by {
		if p.stairs != nil {
			by[l] = p.stairs(func(k int) span { return b[k].ranges[l] })
		} else {
			by[l] = p.bias(func(k int) int64 { return -b[k].ranges[l].lo })
		}
	}
	return p.each(func(k int) *value {
		if c := [4]int64{by[0][k], by[1][k], by[2][k], by[3][k]}; c != all(0) {
			return g.add(b[k], g.constant(c))
		}
		return b[k]
	})
}

// secondFactorIn does so for some lanes of b, which are not negative, and takes the others from old.
func (p *ifmaField) secondFactorIn(g *graph, lanes int, old, b element) element {
	widest := func(k int) span { // one word serves all these lanes
		s := span{1 << 62, 0}
		for l, r := range b[k].ranges {
			if has(lanes, l) {
				s = span{min(s.lo, r.lo), max(s.hi, r.hi)}
			}
		}
		return s
	}
	return p.each(func(k int) *value {
		if p.stairs == nil {
			return g.blend(lanes, old[k], b[k])
		}
		return g.addIn(lanes, old[k], b[k], g.constant(all(p.stairs(widest)[k])))
	})
}

// shared writes the product. Its ranges here only fix the code; call checks those of each caller. Of the constants that
// secondFactor makes here some stay unused in the text.
func (p *ifmaField) shared(callers string) {
	subroutine(fmt.Sprint("product", p.name, "x", width), "times"+p.name+" in _asm/ifma"+p.name+".go. "+callers+"\n"+p.gives+"\n"+
		"The factors start at registers %s and %s. AX points at the seeds and %s at the scratch. LFENCE runs if the low\n"+
		"32 bits of CX & %s are zero. Any vector register may change, but no general register or mask.",
		z(p.a), z(p.b), scratch, pace)
	g := newGraph()
	var a, b element
	for k := range p.limbs {
		a = append(a, g.arrives(p.a+k, p.allFresh(k)))
		b = append(b, g.arrives(p.b+k, p.allFresh(k)))
	}
	for k, x := range p.secondFactor(newGraph(), b) {
		b[k].ranges = x.ranges
	}
	c := p.product(g, a, b, p.plain)
	p.shape = g.shape()
	for _, x := range c {
		g.leave(x, nothing)
	}
	g.emit(p.masks)
	where := "From limb 0 on, the result is in"
	for _, x := range c {
		p.results[width] = append(p.results[width], x.reg)
		where += " " + z(x.reg).Asm()
	}
	Comment(where+".", "The fence spaces products out, so that the clock frequency does not drop (pace in planes.go). Count and pace are public.")
	TESTL(pace.As32(), ECX)
	JNE(LabelRef("free"))
	LFENCE()

	Label("free")
	RET()
}

// call writes g with a call of the product at its end, and returns the results, with which g begins again.
func (p *ifmaField) call(g *graph, m maskSet, a, b element, o offsets) (c element) {
	check := newGraph()
	given := func(e element) element {
		return p.each(func(k int) *value { return check.arrives(nothing, e[k].ranges) })
	}
	checked := p.product(check, given(a), given(b), o)
	if check.shape() != p.shape {
		fail("the product has another form here")
	}
	for _, k := range p.order {
		g.leave(a[k], p.a+k)
		g.leave(b[k], p.b+k)
	}
	g.emit(m)
	var table []int64
	for _, s := range check.seeds {
		table = append(table, s[:]...)
	}
	seeds := constant(table...)
	if name := seeds.Symbol.Name; !strings.HasSuffix(remarks[name], unit) {
		remarks[name] = cmp.Or(remarks[name], "seeds, four words each, for") + " " + unit
	}
	LEAQ(seeds, RAX)
	call(fmt.Sprint("product", p.name, "x", width))
	for k, x := range checked {
		c = append(c, g.arrives(p.results[width][k], x.ranges))
	}
	return c
}

func (p *ifmaField) mul(name string) {
	first, end := R9, R10
	multiplies(name + p.name)
	pointAt(RSI, "a")
	pointAt(first, "b")
	fetch(Param("period"), RBX)
	LEAQ(index(first, RBX), end)
	MOVQ(first, RDX)
	DECQ(RBX)
	Comment("SI walks over a, and DX over b from R9 to R10 and again. BX is 0 if the period is 1.")
	p.masks.set()
	blocks(func() {
		Comment("b, its stairs on P-521, and a")
		factors(p.registers(p.b))
		g := newGraph()
		var a, b element
		for k := range p.limbs {
			a = append(a, g.load(plane(RSI, k), "", p.allLoose(k)))
			b = append(b, g.arrives(p.b+k, p.allLoose(k)))
		}
		c := p.call(g, p.masks, a, p.secondFactor(g, b), p.plain)
		g.note("the carry, if any is left, and the store")
		p.finish(g, p.masks, p.carry(g, c, p.plain))
		ADDQ(U8(8*width), RSI)
		ADDQ(U8(8*width), RDX)
		CMPQ(RDX, end)
		CMOVQCC(first, RDX)
	})
	p.leaveProducts()
}

// finish writes g, and stores e.
func (p *ifmaField) finish(g *graph, m maskSet, e element) {
	within(e, p.allFresh)
	for _, x := range e {
		g.leave(x, nothing)
	}
	g.emit(m)
	var limbs []Register
	for _, x := range e {
		limbs = append(limbs, z(x.reg))
	}
	store(limbs)
}

// sum makes a + bias ± b. Beside any element, a may be what double ends with.
func (p *ifmaField) sum() {
	elements("sum" + p.name)
	pointAt(RSI, "a")
	pointAt(RDX, "b")
	Comment("K1 has all lanes for a difference, K2 for a sum.")
	KMOVQ(addr(Param("sign")), K1)
	KNOTW(K1, K2)
	blocks(func() {
		g := newGraph()
		g.note("a multiple of p, plus a, plus or minus b")
		bias := p.bias(func(k int) int64 { return p.loose(k).hi + 1<<40 }) // room for what carrySum384 takes off limb 0
		var c element
		for k := range p.limbs {
			most := p.loose(k).hi
			for _, s := range p.twice.state(k) {
				most = max(most, natural(s).hi)
			}
			b := g.load(plane(RDX, k), "", p.allLoose(k))
			x := g.add(g.constant(all(bias[k])), g.load(plane(RSI, k), "", same(0, most)))
			x = g.op(vpsubq, nothing, ifSub, x, x, b, func(x, b span) span { return span{minus(x, b).lo, x.hi} })
			x = g.op(vpaddq, nothing, ifAdd, x, x, b, func(x, b span) span { return span{x.lo, plus(x, b).hi} })
			c = append(c, x)
		}
		g.note("the carry and the store")
		p.finish(g, maskSet{ifSub, ifAdd}, p.carrySum(g, c))
		ADDQ(U8(8*width), RSI)
		ADDQ(U8(8*width), RDX)
	})
	leave()
}

func (p *ifmaField) move() {
	elements("move" + p.name)
	pointAt(RDX, "b")
	fetch(Param("step"), RBX)
	SHLQ(U8(5), RBX)
	blocks(func() {
		factors(p.registers(0))
		store(p.registers(0))
		ADDQ(RBX, RDX)
	})
	leave()
}

func z(i int) Register {
	if width == 8 {
		return Y[i].AsZ()
	}
	return Y[i]
}

func (p *ifmaField) registers(from int) (list []Register) {
	for k := range p.limbs {
		list = append(list, z(from+k))
	}
	return list
}

// store writes limbs to the first CX elements at DI: without a mask if there are four, so that loads can follow at once.
func store(limbs []Register) {
	if width == 4 {
		CMPQ(RCX, U8(width))
		JB(LabelRef("part"))
	}
	for k, r := range limbs {
		VMOVDQU64(r, plane(RDI, k))
	}
	if width == 8 {
		return
	}
	JMP(LabelRef("stored"))

	Label("part")
	firstLanes()
	for k, r := range limbs {
		VMOVDQU64(r, K7, plane(RDI, k))
	}

	Label("stored")
}

// blocks runs body on the CX elements at DI, a register's width at a time.
func blocks(body func()) {
	Label("block")
	body()
	ADDQ(U8(8*width), RDI)
	SUBQ(U8(width), RCX)
	JGT(LabelRef("block"))
}

// leave ends a unit.
func leave() {
	VZEROUPPER()
	RET()
}

// leaveProducts ends a unit with products. On P-521 zeros follow them if the top bit of the pace is set (planes.go).
func (p *ifmaField) leaveProducts() {
	if p.name == "521" {
		Comment("On Zen 4, stores of zero push what the products stored out of the store queue (drained in planes.go).")
		TESTQ(pace, pace)
		JPL(LabelRef("leave"))
		acc(VPXORQ, X16, X16)
		for range 40 {
			VMOVDQU64(Y16, Mem{Base: scratch})
		}
		Label("leave")
	}
	leave()
}

// factors loads the elements at DX, or the first of them into all lanes if BX is 0.
func factors(limbs []Register) {
	TESTQ(RBX, RBX)
	JEQ(LabelRef("single"))
	for k, r := range limbs {
		VMOVDQU64(plane(RDX, k), r)
	}
	JMP(LabelRef("loaded"))

	Label("single")
	for k, r := range limbs {
		VPBROADCASTQ(plane(RDX, k), r)
	}

	Label("loaded")
}

// scan picks from two registers of words by a permutation, in the lanes whose index lies among them (chapter 5,
// word planes). The permutation overwrites its index, so each limb starts as a copy. No access to
// memory is under a mask made from digits.
func (p *ifmaField) scan() {
	entry, low, high, eight, found := Y0, Y1, Y2, Y3, Y[8:8+2*p.limbs]
	digits, table, words, at, left := RDX, R9, R10, RAX, RBX
	odd, here := K1, K2
	implement("scan" + p.name)
	fetch(Param("w"), base)
	pointAt(RDI, "d")
	pointAt(RSI, "a")
	fetch(Param("digits").Base(), digits)
	fetch(Param("digits").Len(), RCX)
	fetch(Param("t").Base(), table)
	fetch(Param("t").Len(), words)
	VPBROADCASTQ(constant(8), eight)
	blocks(func() {
		firstLanes()
		Comment("Four digits are read by a load of 16 bytes, since the address steps (secrets.go). The signs go to K1. The indices,",
			"without sign and mark, go to Y0 and to the registers from Y8 on, one for each limb of x and y.")
		VMOVDQU16_Z(Mem{Base: digits}, K7, entry.AsX())
		VPMOVZXWQ(entry.AsX(), entry)
		VPSLLQ(U8(63), entry, low)
		VPTESTMQ(low, low, odd)
		acc(VPSLLQ, U8(49), entry) // without the mark and the sign
		acc(VPSRLQ, U8(50), entry)
		for _, r := range found {
			VMOVDQA64(entry, r)
		}
		MOVQ(table, at)
		MOVQ(words, left)

		Label("group")
		Comment("Eight entries are read whole. K2 selects the lanes whose entry is among them. There a limb replaces the index.",
			"The permutation reads the low three bits of the index.")
		VPCMPUQ(U8(1), eight, entry, here) // entry < 8, without sign: one that has been passed is negative
		acc(VPSUBQ, eight, entry)
		for k, r := range found {
			VMOVDQU(word(at, 8*k), low)
			VMOVDQU(word(at, 8*k+4), high)
			VPERMI2Q(high, low, here, r)
		}
		ADDQ(U32(64*len(found)), at)
		SUBQ(U32(8*len(found)), left)
		JGT(LabelRef("group"))
		Comment("x is stored, and y or its negative")
		for k, r := range found[:p.limbs] {
			VMOVDQU64(r, K7, plane(RDI, k))
		}
		for k, r := range found[p.limbs:] {
			VPBROADCASTQ(constant(p.negation[k]), low)
			VPSUBQ(r, low, odd, r)
			VMOVDQU64(r, K7, plane(RSI, k))
		}
		Comment("The masks are secret, and are cleared.")
		KXORW(odd, odd, odd)
		KXORW(here, here, here)
		ADDQ(U8(8*width), RSI)
		ADDQ(U8(2*width), digits)
	})
	leave()
}

// pace has the argument of that name.
var pace = R12

// multiplies opens a unit with products.
func multiplies(name string) {
	elements(name)
	LEAQ(plane(base, int(space.Underlying().(*types.Array).Len())-1), scratch)
	fetch(Param("pace"), pace)
	setFlags()
}
