package main

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The units of the field "ifma" work on four elements at a time, limb k of each in one register (chapter 10).
// In memory limb k of element i lies at word k·stride + i. One product serves MUL, TWICE and STEP; it is written
// as a graph (graph.go), and each call is checked on the ranges of its own factors.
//
// IFMA multiplies numbers without a sign, so constants that are zero modulo p keep limbs from being negative. A unit of
// a limb of w bits is 2^w.
//
//	multiple, bias, negation  n·p with large limbs, added where an element is subtracted
//	stairs (steps, in units)  zero, added to the second factor on P-521, whose limbs the product subtracts from each other
//	raise                     units on the limbs of a product, from which a loop subtracts, or that serve as stairs
//	lift                      n·p in the columns on P-521, which could else be negative (astray; differences in STEP)
//	start                     what a sum of the product begins with: lift less raise; on P-384 also what keeps v ≥ 0
//	seed                      a start or a raise as the product reads it, from its caller's table
type ifmaField struct {
	name  string
	prime *big.Int
	format
	fresh, loose func(k int) span      // limb k as a product or a sum leaves it, and of any element
	multiple     func(n int64) []int64 // of p, from which about n units can be taken in each limb
	negation     []int64               // the multiple from which SCAN subtracts; bias in c/ifma.c
	carrySum     func(g *graph, c element) element

	a, b    int     // the first registers of the factors of the product
	order   []int   // in which limbs are taken between products
	masks   maskSet // that the product needs
	needs   string  // of its caller, in words
	gives   string  // a limb, or a column that carry has yet to cut
	product func(g *graph, a, b element, o offsets) element
	carry   func(g *graph, c element, o offsets) element // what is left to the caller
	stairs  func(r func(k int) span) []int64             // that the second factor needs, if any
	squares bool                                         // product has a shorter form for a = b
	shapes  map[string][]string                          // of the shared routines
	results map[string][]int                             // the registers in which they leave their results

	plain offsets // of MUL
	above offsets // of products from which CHORD subtracts
	twice twiceOffsets
	step  [5]offsets
	slack [4]int64 // how far the state of STEP lies above fresh
	// Intel's cores lower their clock sooner for P-521, as measured: its fence for PACED waits for the whole product, and
	// TWICE heeds SPACED.
	hot    bool
	spaced int // under SPACED, TWICE has a fence in one turn of so many
}

// offsets are what a product adds for nothing, in each lane. raise puts units on each limb of the result; the starts
// take as much off, from the limb above on P-521 and modulo p on P-384. lift·p is added before the carry (P-521).
type offsets struct {
	raise [4][11]int64
	lift  [4]int64
	seeds bool // the carry reads the raise as seeds
	// P-384 in gen/lanes.go: no raise, starts for all factors below widest, and what is taken from the product.
	widest int64
	quick  bool // shorter chains for more sums, where one product waits for the other
	less   *element
}

func init() {
	units := map[string]string{"MUL": "mul+32", "MULBY": "mul+0", "SQR": "sqr+32", "ADD": "sum+0", "SUB": "sum+255", "MOV": "move+32",
		"FILL": "move+0", "SET": "set", "GET": "get", "SCAN": "scan", "TWICE": "twice", "STEP": "step", "CHORD": "chord+32", "CHORDBY": "chord+0",
		"BASE": "routine+0", "TIMES": "routine+1",
		"DIVIDE": "divide+0", "PAIR": "divide+1", "ASK": "ask"}
	for _, p := range []*ifmaField{ifma384, ifma521} {
		labels := map[string]string{}
		for code, unit := range units {
			labels[code] = p.name + unit
		}
		x86Fields = append(x86Fields, x86Field{p.name, true, false, labels, p.write})
		narrow := map[string]string{}
		for code, unit := range units {
			if layout(code) < layout("BASE") {
				narrow[code] = narrowName(p.name) + unit
			}
		}
		x86Fields = append(x86Fields, x86Field{narrowName(p.name), true, true, narrow, p.writeNarrow})
	}
}

// The width that is being written: four lanes, but for a second form of MUL, for which write changes it.
var lanes = 4

func (p *ifmaField) write(f *file) {
	p.checkBorders()
	p.results, p.shapes = map[string][]int{}, map[string][]string{}
	f.begin(p.name+"set", "SET. Changes X0.")
	p.set(f)
	f.begin(p.name+"get", "GET. Changes X0, X1, SI, DX and what reduce changes.")
	p.get(f)
	text, contract := p.shared(f, false)
	f.begin(p.name+"product4", contract...)
	f.line("%s", text)
	wide := func(unit string) { // goes on into the unit for four lanes
		f.KMOVW(K0, EAX)
		f.TESTL(imm32(layout("WIDE")), EAX)
		f.JEQ(unitAt(p.name + unit + "4"))
		f.CMPQ(RCX, imm8(8))
		f.JAE(unitAt(p.name + unit + "8"))
	}
	f.begin(p.name+"sqr", "SQR: as MUL, or by a routine for squares. A few elements among wide units would not earn the fetch of its code.")
	if p.squares {
		wide("sqr")
	}
	f.MOVQ(RSI, RDX)
	f.JMP(unitAt(p.name + "mul"))
	f.begin(p.name+"mul", "MUL if BX is 32, MULBY if it is 0. Eight elements at a time if K0 has WIDE.")
	f.KMOVW(K0, EAX)
	f.TESTL(imm32(layout("WIDE")), EAX)
	f.JEQ(unitAt(p.name + "mul4"))
	f.CMPQ(RCX, imm8(8))
	f.JAE(unitAt(p.name + "mul8"))
	f.note("goes on into mul4")
	f.begin(p.name+"mul4", "MUL and MULBY, four elements at a time.", fmt.Sprintf(
		"In this field limb k of an element lies %d·k bytes behind limb 0, and K7 has the lanes that are stored.", 8*stride))
	p.mul(f)
	f.begin(p.name+"sum", "ADD if BX is 0, SUB if it is 255. Eight elements at a time if K0 has WIDE.")
	wide("sum")
	f.begin(p.name+"sum4", "ADD and SUB, with a carry. One text serves both: K1 lets the subtraction act, or K2 the addition.")
	p.sum(f)
	f.begin(p.name+"move", "MOV if BX is 32, FILL if it is 0. Eight elements at a time if K0 has WIDE.")
	wide("move")
	f.begin(p.name+"move4", "MOV and FILL.")
	movePlanes(f, p.limbs())
	f.begin(p.name+"scan", "SCAN, four digits at a time, over a table as table in c/ifma.c writes it.",
		"The x go to DI and the n to SI. DX points to the digits and R9 to the table, and R10 counts its entries (Ltable).")
	f.TESTL(imm32(8), R10L)
	f.JNE(unitAt(p.name + "scan4"))
	wide("scan")
	f.JMP(unitAt(p.name + "scan4"))
	f.begin(p.name+"chord", "CHORD if BX is 32, CHORDBY if it is 0. R9 = &n1, R10 = &x2, R12 = &n2, R13 = &C.")
	chordOperands(f)
	wide("chord")
	f.JMP(unitAt(p.name + "chord4"))
	f.begin(p.name+"step", "STEP, as fastp_step in c/formulas.c (gen/ifmaloops.go). R9 points to d, R10 counts, R11 and R13 run along the columns.",
		"Round i leaves d[4i] to d[4i + 3]. z in d[15] is of round 3, and (e, X, w, b) of round 4, both of the turn before.")
	ifChain(f, p.name+"step8", 16)
	p.stepUnit(f)
	// Short calls in 512 bits do not run what follows, up to product8.
	f.begin(p.name+"scan4", "SCAN, four digits at a time.")
	scanPlanes(f, p.negation)
	if p.squares {
		text, contract = p.shared(f, true)
		f.begin(p.routine(true), contract...)
		f.line("%s", text)
		f.begin(p.name+"sqr4", "SQR, four elements at a time.")
		p.sqr(f)
	}
	f.begin(p.name+"twice", "TWICE, as fastp_plane_double in c/formulas.c (gen/ifmaloops.go). CX counts.",
		"d[0] to d[3] are (ee, G, u, tt), d[4] to d[7] the state (s, eta, t, H). Ends in sum, with zeros in d[8] to d[11].")
	ifChain(f, p.name+"twice8", 0)
	p.twiceUnit(f)
	f.begin(p.name+"chord4", "CHORD, four pairs at a time.")
	p.chordUnit(f)
	f.RET()

	lanes = 8
	text, contract = p.shared(f, false)
	f.begin(p.name+"product8", append([]string{"As product4, in 512 bits, with the first word of each seed in all lanes."}, contract[1:]...)...)
	f.line("%s", text)
	f.begin(p.name+"mul8", "MUL and MULBY, eight elements at a time, for CX of 8 or more; mul4 takes the rest.")
	f.ADDQ(RBX, RBX)
	f.remark("the step of b")
	p.mul(f)
	f.SHRQ(imm8(1), RBX)
	f.TESTQ(RCX, RCX)
	f.JNE(unitAt(p.name + "mul4"))
	f.RET()
	rest := func(unit string) {
		f.TESTQ(RCX, RCX)
		f.JNE(unitAt(p.name + unit + "4"))
		f.RET()
	}
	if p.squares {
		text, contract = p.shared(f, true)
		f.begin(p.routine(true), contract...)
		f.line("%s", text)
		f.begin(p.name+"sqr8", "As sqr4, eight elements at a time.")
		p.sqr(f)
		f.MOVQ(RSI, RDX)
		rest("mul")
	}
	f.begin(p.name+"sum8", "As sum4, eight elements at a time, for CX of 8 or more; sum4 takes the rest.")
	p.sum(f)
	rest("sum")
	f.begin(p.name+"move8", "As move4, eight elements at a time.")
	f.ADDQ(RBX, RBX)
	blocks(f, RBX, width(), func() {
		factors(f, RSI, p.limbs(), 0)
		storeLanes(f, registersFrom(0, p.limbs()))
	})
	f.SHRQ(imm8(1), RBX)
	rest("move")
	f.begin(p.name+"scan8", "As scan4, eight digits and sixteen entries at a time.")
	scanPlanes(f, p.negation)
	rest("scan")
	f.begin(p.name+"chord8", "As chord4, eight pairs at a time.")
	f.ADDQ(RBX, RBX)
	p.chordUnit(f)
	f.SHRQ(imm8(1), RBX)
	rest("chord")
	p.chains(f)
	lanes = 4
	if p == ifma521 {
		tangents(f)
	}
	bits := map[string]int{"ifma384": 384, "ifma521": 521}[p.name]
	routineUnit(f, "ifma", bits)
	divide(f, p.prime)
}

// firstAsks prefetches the code between two labels of the field. A comb begins with a single doubling.
func firstAsks(f *file, from, to string) {
	field := "L" + f.unit[:7]
	f.CMPQ(RCX, imm8(1))
	f.JNE(f.to("asked"))
	ahead(f, "ahead", f.PREFETCHT0, LabelRef(field+from), LabelRef(field+to))
	f.label("asked")
}

// checkBorders checks the ranges that units outside the graphs rely on: what SCAN negates and what STEP leaves is
// loose, TWICE's state is not negative, and GET reads less than 4p.
func (p *ifmaField) checkBorders() {
	most, four := new(big.Int), new(big.Int)
	for i, k := range p.limb {
		fresh, loose := p.fresh(k), p.loose(k)
		if p.negation[k] < fresh.hi || p.negation[k] > loose.hi || fresh.hi+slices.Max(p.slack[:]) > loose.hi {
			panic(p.name + ": a limb is not loose")
		}
		for _, s := range p.twice.state(k) {
			natural(s)
		}
		most.Add(most, new(big.Int).Lsh(big.NewInt(loose.hi), uint(p.at[i])))
	}
	if most.Cmp(four.Lsh(p.prime, 2)) >= 0 {
		panic(p.name + ": an element may reach 4p")
	}
}

func (p *ifmaField) limbs() int { return len(p.limb) }

func (p *ifmaField) allFresh(k int) ranges { return same(p.fresh(k).lo, p.fresh(k).hi) }
func (p *ifmaField) allLoose(k int) ranges { return same(p.loose(k).lo, p.loose(k).hi) }

// each makes an element limb by limb.
func (p *ifmaField) each(limb func(k int) *value) element {
	e := make(element, p.limbs())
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
		if !slices.ContainsFunc(p.limb, func(k int) bool { return m[k] < most(k) }) {
			return m
		}
	}
}

// raised makes a second factor of b, which may be negative, by the stairs or a bias.
func (p *ifmaField) raised(g *graph, b element) element {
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
			return g.add(b[k], g.constant(c)).as("b%d, with %s", k, []string{"a bias", "the stairs"}[oneIf(p.stairs != nil)])
		}
		return b[k]
	})
}

// raisedIn does so for some lanes of b, which are not negative, and takes the others from old.
func (p *ifmaField) raisedIn(g *graph, mask int, old, b element) element {
	widest := func(k int) span { // one word serves all these lanes
		s := span{1 << 62, 0}
		for l, r := range b[k].ranges {
			if has(mask, l) {
				s = span{min(s.lo, r.lo), max(s.hi, r.hi)}
			}
		}
		return s
	}
	return p.each(func(k int) *value {
		if p.stairs == nil {
			return g.blend(mask, old[k], b[k])
		}
		return g.addIn(mask, old[k], b[k], g.constant(all(p.stairs(widest)[k]))).as("b%d, with the stairs", k)
	})
}

// shared returns the text of the product and its contract. Its ranges here only fix the code; call checks those of each
// caller.
func (p *ifmaField) shared(to *file, square bool) (text string, contract []string) {
	f := x86File()
	f.unit, f.forIFMA = p.routine(square), to.forIFMA
	fence := func() {
		f.note(pacing, "PACED")
		f.KMOVW(K0, EBP)
		f.TESTL(imm32(layout("PACED")), EBP)
		f.JEQ(f.to("free"))
		f.LFENCE()
		f.label("free")
	}
	if !p.hot && lanes > 2 {
		fence()
	}
	g := newGraph()
	var a, b element
	for k := range p.limbs() {
		a = append(a, g.arrives(p.a+k, p.allFresh(k)).as("a%d", k))
		b = append(b, g.arrives(p.b+k, p.allFresh(k)).as("b%d", k))
	}
	for k, x := range p.raised(newGraph(), b) {
		b[k].ranges = x.ranges
	}
	if square {
		b = a
	}
	c := p.product(g, a, b, p.plain)
	p.shapes[f.unit] = g.shape()
	for _, x := range c {
		g.leave(x, nothing)
	}
	m := slices.Clone(p.masks)
	remain := make([]int, len(c))
	if square { // keeps its registers
		remain = nil
	}
	f.timed(f.unit, remain, func() {
		g.emit(f, &m)
		for k := range remain {
			remain[k] = c[k].reg
		}
	})
	if len(m) != len(p.masks) {
		panic("the product needs a mask that its callers do not set")
	}
	if p.hot {
		fence()
	}
	f.RET()
	var results []Op
	for _, x := range c {
		p.results[f.unit], results = append(p.results[f.unit], x.reg), append(results, z(x.reg))
	}
	n := p.limbs() - 1
	return strings.TrimSuffix(f.String(), "\n"), []string{fmt.Sprintf("The product a·b of gen/%s.go, for MUL, TWICE and STEP.", "ifma"+p.name[len(p.name)-3:]),
		fmt.Sprintf("In: a0 to a%d in %s to %s, b0 to b%[1]d in %[4]s to %s, AX = &seeds. %s", n, z(p.a).Asm(), z(p.a+n).Asm(), z(p.b).Asm(), z(p.b+n).Asm(), p.needs),
		fmt.Sprintf("Out: %ss 0 to %d in %s.", p.gives, n, named(results)),
		"Changes BP, the vector registers and the scratch at R14, where values are spilled; no mask.",
		"The generator checks the ranges for each call: limbs and their sums lie in [0, 2^52) as factors (call in gen/ifma.go)."}
}

// pacing stands before the fences that a bit of PACE turns on.
const pacing = "%s: a fence, so that the core keeps its clock (chapter 11); results and constant time do not rest on it"

// call writes g with a call of the product at its end, and returns the results, with which g begins again.
func (p *ifmaField) call(g *graph, f *file, m *maskSet, a, b element, o offsets) (c element) {
	square := p.squares && slices.Equal(a, b)
	checked, seeds := p.check(a, b, o, square)
	for _, k := range p.order {
		g.leave(a[k].as("a%d", k), p.a+k)
		if !square {
			g.leave(b[k].as("b%d", k), p.b+k)
		}
	}
	g.emit(f, m)
	f.LEAQ(seeds, RAX)
	f.remark("the seeds of this call")
	f.CALL(unitAt(p.routine(square)))
	for k, x := range checked {
		c = append(c, g.arrives(p.results[p.routine(square)][k], x).as("%s %d", p.gives, k))
	}
	return c
}

// check writes the routine again, on the ranges of a call, and returns those of the result and the address of the seeds.
func (p *ifmaField) check(a, b element, o offsets, square bool) (result []ranges, seeds Mem) {
	check := newGraph()
	like := func(e element) (copied element) {
		for _, x := range e {
			copied = append(copied, check.arrives(nothing, x.ranges))
		}
		return copied
	}
	if a, b = like(a), like(b); square {
		b = a
	}
	for _, x := range p.product(check, a, b, o) {
		result = append(result, x.ranges)
	}
	if !slices.Equal(check.shape(), p.shapes[p.routine(square)]) {
		panic("the product depends on its caller")
	}
	var table []uint64
	for _, s := range check.seeds {
		if lanes == 8 && s != all(s[0]) {
			panic("the lanes differ")
		}
		table = append(table, uint64(s[0]), uint64(s[1]), uint64(s[2]), uint64(s[3]))
	}
	return result, wideWords(table)
}

func (p *ifmaField) mul(f *file) {
	m := slices.Clone(p.masks)
	m.set(f)
	blocks(f, width(), RBX, func() {
		factors(f, RDX, p.limbs(), p.b)
		g := newGraph()
		var a, b element
		for k := range p.limbs() {
			a = append(a, g.load(plane(RSI, k), p.allLoose(k)).as("a%d", k))
			b = append(b, g.arrives(p.b+k, p.allLoose(k)).as("b%d", k))
		}
		c := p.carry(g, p.call(g, f, &m, a, p.raised(g, b), p.plain), p.plain)
		p.finish(g, f, &m, len(p.masks), c)
	})
}

// sum makes a + bias ± b. Beside any element, a may be the state that TWICE ends with.
func (p *ifmaField) sum(f *file) {
	m := maskSet{ifSub, ifAdd}
	f.KMOVW(EBX, K1)
	f.KNOTW(K1, K2)
	blocks(f, width(), width(), func() {
		g := newGraph()
		const room = 1 << 40 // carrySum384 takes 2^32 times a carry below 2^8 off the lowest limb
		bias := p.bias(func(k int) int64 { return p.loose(k).hi + room })
		var c element
		for k := range p.limbs() {
			most := p.loose(k).hi
			for _, s := range p.twice.state(k) {
				most = max(most, s.hi)
			}
			b := g.load(plane(RDX, k), p.allLoose(k)).as("b%d", k)
			x := g.add(g.constant(all(bias[k])), g.load(plane(RSI, k), same(0, most)).as("a%d", k)).as("with a bias")
			x = g.op("VPSUBQ", nothing, ifSub, x, x, b, func(x, b span) span { return span{minus(x, b).lo, x.hi} })
			x = g.op("VPADDQ", nothing, ifAdd, x, x, b, func(x, b span) span { return span{x.lo, plus(x, b).hi} })
			c = append(c, x)
		}
		p.finish(g, f, &m, 2, p.carrySum(g, c))
	})
}

// finish writes g, and stores its result c. set counts the masks that the unit has loaded; K7 belongs to blocks.
func (p *ifmaField) finish(g *graph, f *file, m *maskSet, set int, c element) {
	within(c, p.allFresh)
	for _, x := range c {
		g.leave(x, nothing)
	}
	g.emit(f, m)
	if len(*m) != set || set == 7 {
		panic("a mask is not set, or K7 is taken")
	}
	var registers []int
	for _, x := range c {
		registers = append(registers, x.reg)
	}
	storeLanes(f, registers)
}

// z is register i at the width of the moment.
func z(i int) VecPhysical {
	return map[int]func(int) VecPhysical{2: xmm, 4: y, 8: zmm}[lanes](i)
}

// width is the size of a register in bytes.
func width() Op { return imm8(8 * lanes) }

// plane is the address of limb k behind base.
func plane(base Register, k int) Mem { return at(stride*k, base) }

// first sets K7 to the first CX lanes, or to all lanes if CX is larger. CX is public, and below 256 as BZHI needs.
func first(f *file) {
	f.MOVQ(I32(-1), RAX)
	f.BZHIQ(RCX, RAX, RAX)
	f.KMOVW(EAX, K7)
}

func registersFrom(r, n int) (list []int) {
	for k := range n {
		list = append(list, r+k)
	}
	return list
}

// storeLanes writes limbs to the lanes K7 of d: without a mask if all are wanted, so that loads can follow at once.
func storeLanes(f *file, registers []int) {
	if lanes <= 4 {
		f.CMPQ(RCX, imm8(lanes))
		f.JB(f.to("part"))
	}
	for k, r := range registers {
		f.VMOVDQU64(z(r), plane(RDI, k))
	}
	if lanes == 8 {
		return
	}
	f.JMP(f.to("stored"))
	f.label("part")
	for k, r := range registers {
		f.VMOVDQU64(z(r), K7, plane(RDI, k))
	}
	f.label("stored")
}

// blocks runs body on the n elements at d, a and b, a register's width at a time. K7 marks the lanes to be stored. With
// eight lanes it stops, without returning, when fewer are left. The other lanes work on the words behind the elements,
// whatever their ranges; in products and sums lanes do not mix. There a block loads before it stores, so d may be a, or b
// but for MULBY.
func blocks(f *file, stepA, stepB Op, body func()) {
	f.label("block")
	if lanes <= 4 {
		first(f)
	}
	body()
	f.ADDQ(width(), RDI)
	f.ADDQ(stepA, RSI)
	f.ADDQ(stepB, RDX)
	f.SUBQ(imm8(lanes), RCX)
	if lanes == 8 {
		f.CMPQ(RCX, imm8(8))
		f.JAE(f.to("block"))
		return
	}
	f.JGT(f.to("block"))
	f.RET()
}

// factors loads n limbs at base into the registers from r on: those of each element if BX is not 0, and those of the
// first in all lanes if it is.
func factors(f *file, base Register, n, r int) {
	f.TESTQ(RBX, RBX)
	f.JEQ(f.to("first"))
	for k := range n {
		move(f, r+n-1, plane(base, k), z(r+k)) // all in the form that the last needs
	}
	f.JMP(f.to("both"))
	f.label("first")
	for k := range n {
		f.VPBROADCASTQ(plane(base, k), z(r+k))
	}
	f.label("both")
}

// movePlanes is MOV, or FILL if BX is 0.
func movePlanes(f *file, limbs int) {
	f.TESTQ(RBX, RBX)
	f.JNE(f.to("block"))
	f.CMPQ(RCX, imm8(8))
	f.JB(f.to("block"))
	for k := range limbs {
		f.VPBROADCASTQ(plane(RSI, k), z(k))
	}
	f.label("line") // eight elements a turn
	for k := range limbs {
		for at := 0; at < 64; at += 8 * lanes {
			f.VMOVDQU(z(k), plane(RDI, k).Offset(at))
		}
	}
	f.ADDQ(imm8(64), RDI)
	f.SUBQ(imm8(8), RCX)
	f.CMPQ(RCX, imm8(8))
	f.JAE(f.to("line"))
	f.TESTQ(RCX, RCX)
	f.JNE(f.to("block"))
	f.RET()
	blocks(f, RBX, width(), func() {
		factors(f, RSI, limbs, 0)
		storeLanes(f, registersFrom(0, limbs))
	})
}

// A format says which limbs an element has, from the lowest up, and where each begins and ends in the number.
type format struct{ limb, at []int }

// set cuts a number into limbs.
func (t format) set(f *file) {
	for i, k := range t.limb {
		f.VMOVQ(byteAt(t.at[i]/8, RSI), X0)
		f.VPSLLQ(imm8(64-t.at[i+1]+t.at[i]/8*8), X0, X0)
		f.VPSRLQ(imm8(64-t.at[i+1]+t.at[i]), X0, X0)
		f.VMOVQ(X0, plane(RDI, k))
	}
	f.RET()
}

// get adds up the limbs from the lowest and writes the finished bytes as it goes. A limb is below 2^50 and moves up by 7
// bits at most, so the sum fits a word. The number is below 4p (checkBorders), and each reduce takes p off if it can.
func (t format) get(f *file) {
	f.VPXOR(X0, X0, X0)
	f.VMOVDQU(X0, byteAt(40, RDI))
	f.VMOVDQU(X0, byteAt(56, RDI))
	f.remark("words 5 to 8, for the bytes above the number")
	for i, k := range t.limb {
		f.VMOVQ(plane(RSI, k), X1)
		f.VPSLLQ(imm8(t.at[i]%8), X1, X1)
		f.VPADDQ(X1, X0, X0)
		f.VMOVQ(X0, byteAt(t.at[i]/8, RDI))
		f.VPSRLQ(imm8((t.at[i+1]/8-t.at[i]/8)*8), X0, X0)
	}
	f.MOVQ(RDI, RSI)
	f.note("below 4p: reduce takes p, the first slot, off if it can, and keeps DI, SI, DX and R8")
	f.MOVQ(R14, RDX)
	f.CALL(unitAt("reduce"))
	f.CALL(unitAt("reduce"))
	f.JMP(unitAt("reduce"))
}

// scanPlanes sets the limbs of the elements at DI and at SI to those of entry digit>>1, and takes the latter from bias
// if the digit is odd. The table has groups of eight entries, limb by limb. A permutation picks from two registers of
// words, and a mask keeps the lanes whose index lies among them (chapter 5, word planes). index falls by 8 with each
// group and is compared without a sign, so it is below 8 once. The permutation reads the low three bits of the register
// that it writes, which still has the first index then.
func scanPlanes(f *file, bias []int64) {
	limbs := len(bias)
	const x = 8 // the limbs of x from this register on, then those of n
	index, sign, eight, low, high, odd, here := z(0), z(1), z(2), z(3), z(4), K2, K3
	second := map[int]int{2: 16, 4: 32, 8: 128 * limbs}[lanes] // the other half of the group, or the next group
	put := func(r Register, to Mem) {
		if lanes <= 4 {
			f.VMOVDQU64(r, K7, to)
		} else {
			f.VMOVDQU64(r, to)
		}
	}
	digits, table, entries, at, left := RDX, R9, R10, RAX, RBX
	f.VPBROADCASTQ(word(uint64(2*lanes)), eight)
	blocks(f, width(), imm8(2*lanes), func() {
		f.VMOVDQU(ptr(digits), X0)
		f.remark("sixteen bytes for eight, since the address steps (x86.go)")
		f.VPMOVZXWQ(X0, index)
		f.VPSLLQ(imm8(63), index, sign)
		f.VPTESTMQ(sign, sign, odd)
		f.remark("the odd digits")
		f.VPSRLQ(imm8(1), index, index)
		for k := range 2 * limbs { // the index until the word takes its place
			f.VMOVDQA64(index, z(x+k))
		}
		f.MOVQ(table, at)
		f.MOVQ(entries, left)
		f.label("group")
		for half := range max(1, 4/lanes) { // two registers hold four entries in 128 bits
			f.note("the lanes whose index is below %d", 2*lanes)
			f.VPCMPUQ(imm8(1), eight, index, here)
			f.VPSUBQ(eight, index, index)
			for k := range 2 * limbs {
				f.VMOVDQU64(byteAt(64*k+32*half, at), low)
				f.VMOVDQU64(byteAt(64*k+32*half+second, at), high)
				f.VPERMI2Q(high, low, here, z(x+k))
			}
		}
		f.ADDQ(imm32(32*max(lanes, 4)*limbs), at)
		f.SUBQ(imm8(2*max(lanes, 4)), left)
		f.JGT(f.to("group"))
		for k := range limbs {
			put(z(x+k), plane(RDI, k))
		}
		f.note("n, or the negation less n for odd digits")
		for k := range limbs {
			limb := z(x + limbs + k)
			f.VPBROADCASTQ(word(uint64(bias[k])), low)
			f.VPSUBQ(limb, low, odd, limb)
			put(limb, plane(RSI, k))
		}
	})
}
