package main

import (
	"fmt"
	"math"
	"math/big"
	"slices"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// Arithmetic modulo the prime of P-384 in floating point, for public numbers alone: the time of these instructions can
// depend on their operands (chapter 13). An element has eight limbs at the bits 48i, integers of either sign, each in a
// double. Eight vectors hold four elements, limb i at byte 32i. Rounding is to nearest, as enter sets it.
//
// The generator knows each register as an exact: a rational combination of unknown integers with bounds. From that it
// checks that every result is exact or lies in one binade, and that product and carry give the right residue.

// The limbs of a product or a carry are within fpUnit. A product takes limbs within fpFactor whose products are within fpRoom.
const fpUnit, fpFactor, fpRoom = 1<<47 + 1<<41, 1<<51 - 1, 0x1p98 - 0x1p88

// An exact maps unknowns to their factors; the empty name stands for 1.
type exact map[string]*big.Rat

func twoTo(n int) *big.Rat   { return new(big.Rat).SetFloat64(math.Ldexp(1, n)) }
func rat(x float64) *big.Rat { return new(big.Rat).SetFloat64(x) }

// fpBits is n bits of x from bit at on, in two's complement.
func fpBits(x *big.Int, at, n int) uint64 {
	x = new(big.Int).Rsh(x, uint(at))
	return x.Mod(x, twoTo(n).Num()).Uint64()
}

// and is x + c·y.
func (x exact) and(c *big.Rat, y exact) exact {
	z := exact{}
	for name, a := range x {
		z[name] = a
	}
	for name, b := range y {
		if z[name] = new(big.Rat).Mul(c, b); x[name] != nil {
			z[name].Add(z[name], x[name])
		}
	}
	return z
}
func (x exact) by(c *big.Rat) exact { return exact{}.and(c, x) }

// An fpValue is a vector: a double that equals is, or a word that equals it modulo 2^64.
type fpValue struct {
	op      string // none for what lies in memory
	imm     int
	in      []*fpValue // as avo takes them; the first may come from memory
	onto    bool       // the result takes the place of the last operand
	is      exact
	double  bool
	grid    int    // a double is a multiple of 2^grid
	bits    uint64 // of a constant
	address Mem
	reg     int
	uses    []int
}

// An fpGraph is straight code without registers.
type fpGraph struct {
	values []*fpValue
	bounds map[string][2]*big.Rat
	stored exact
}

// unknown makes an integer from lo to hi.
func (g *fpGraph) unknown(name string, lo, hi *big.Rat) exact {
	if name == "" {
		name = fmt.Sprint("#", len(g.bounds))
	}
	g.bounds[name] = [2]*big.Rat{lo, hi}
	return exact{name: twoTo(0)}
}

func (g *fpGraph) span(x exact) (lo, hi *big.Rat) {
	lo, hi = new(big.Rat), new(big.Rat)
	for name, c := range x {
		b := g.bounds[name]
		lo.Add(lo, new(big.Rat).Mul(c, b[oneIf(c.Sign() < 0)]))
		hi.Add(hi, new(big.Rat).Mul(c, b[oneIf(c.Sign() >= 0)]))
	}
	return lo, hi
}

// inside stops the generator unless lo ≤ x < hi.
func (g *fpGraph) inside(x exact, lo, hi *big.Rat, what string) {
	a, b := g.span(x)
	require(lo.Cmp(a) <= 0 && b.Cmp(hi) < 0, what)
}

func (g *fpGraph) write(v *fpValue) *fpValue {
	v.reg = nothing
	g.values = append(g.values, v)
	return v
}

// limb is a double in memory, within most.
func (g *fpGraph) limb(name string, at Mem, most float64) *fpValue {
	return &fpValue{is: g.unknown(name, rat(-most), rat(most)), double: true, address: at, reg: nothing}
}

// fpConstants are vectors, at the label Ldoubles.
var fpConstants [][4]uint64

func fpConstant(x [4]uint64) Mem {
	if !slices.Contains(fpConstants, x) {
		fpConstants = append(fpConstants, x)
	}
	return NewDataAddr(NewStaticSymbol("Ldoubles"), 32*slices.Index(fpConstants, x))
}

func fpData(f *file) {
	f.line("Ldoubles:")
	for _, x := range fpConstants {
		f.line("\t.quad %#x, %#x, %#x, %#x", x[0], x[1], x[2], x[3])
	}
}

func (g *fpGraph) word(x uint64) *fpValue {
	return &fpValue{is: exact{"": new(big.Rat).SetUint64(x)}, bits: x, address: fpConstant([4]uint64{x, x, x, x}), reg: nothing}
}
func (g *fpGraph) number(x float64) *fpValue {
	v := g.word(math.Float64bits(x))
	v.is, v.double = exact{"": rat(x)}, true
	for v.grid = 60; !new(big.Rat).Quo(rat(x), twoTo(v.grid)).IsInt(); v.grid-- {
	}
	return v
}

// gridOf is the grid of the true result of a sum, or of a product and a sum.
func gridOf(in []*fpValue) int {
	require(!slices.ContainsFunc(in, func(v *fpValue) bool { return !v.double }), "a word for a double")
	if len(in) == 3 {
		return min(in[0].grid+in[1].grid, in[2].grid)
	}
	return min(in[0].grid, in[1].grid)
}

// exactly writes an instruction whose result x needs no rounding: a multiple of 2^grid within 2^(53+grid).
func (g *fpGraph) exactly(op string, x exact, in ...*fpValue) *fpValue {
	grid := gridOf(in)
	g.inside(x, new(big.Rat).Neg(twoTo(53+grid)), twoTo(53+grid), "an inexact "+op)
	return g.write(&fpValue{op: op, in: in, onto: len(in) == 3, is: x, double: true, grid: grid})
}

// rounded writes one whose true result x is an integer in [2^e, 2^(e+1)), which moves by at most half of 2^(e−52).
func (g *fpGraph) rounded(op string, x exact, e int, in ...*fpValue) *fpValue {
	require(gridOf(in) >= 0 && e > 52, "not an integer: "+op)
	g.inside(x, twoTo(e), new(big.Rat).Sub(twoTo(e+1), twoTo(e-52)), "not in its binade: "+op)
	x = x.and(twoTo(0), g.unknown("", new(big.Rat).Neg(twoTo(e-53)), twoTo(e-53)))
	return g.write(&fpValue{op: op, in: in, onto: len(in) == 3, is: x, double: true, grid: e - 52})
}

func (g *fpGraph) plus(a, b *fpValue) *fpValue {
	return g.exactly("VADDPD", a.is.and(twoTo(0), b.is), b, a)
}
func (g *fpGraph) minus(a, b *fpValue) *fpValue {
	return g.exactly("VSUBPD", a.is.and(rat(-1), b.is), b, a)
}

// times is the product of a combination of the a[i] with one of the b[j], whose products are the unknowns aibj.
func (g *fpGraph) times(x, y *fpValue) exact {
	z := exact{}
	for a, c := range x.is {
		for b, d := range y.is {
			z[a+b] = new(big.Rat).Mul(c, d)
			require(g.bounds[a+b][0] != nil, "no bound for "+a+b)
		}
	}
	return z
}

// pattern reads a double in [2^e, 2^(e+1)) as a word, which counts in units of 2^(e−52); real does the opposite.
func (g *fpGraph) pattern(v *fpValue, e int) *fpValue {
	g.inside(v.is, twoTo(e), twoTo(e+1), "a pattern of another binade")
	v.is, v.double = v.is.by(twoTo(52-e)).and(twoTo(52), exact{"": rat(float64(e + 1022))}), false
	return v
}
func (g *fpGraph) real(v *fpValue, e int) *fpValue {
	v.is, v.double, v.grid = v.is.and(twoTo(52), exact{"": rat(-float64(e + 1022))}).by(twoTo(e-52)), true, e-52
	g.inside(v.is, twoTo(e), twoTo(e+1), "a word of another binade")
	return v
}

func (g *fpGraph) onWords(op string, imm int, x exact, in ...*fpValue) *fpValue {
	require(!slices.ContainsFunc(in, func(v *fpValue) bool { return v.double }), "a double for a word")
	return g.write(&fpValue{op: op, imm: imm, in: in, is: x})
}
func (g *fpGraph) add(a, b *fpValue) *fpValue {
	if a == nil {
		return b
	}
	return g.onWords("VPADDQ", nothing, a.is.and(twoTo(0), b.is), b, a)
}
func (g *fpGraph) sub(a, b *fpValue) *fpValue {
	return g.onWords("VPSUBQ", nothing, a.is.and(rat(-1), b.is), b, a)
}
func (g *fpGraph) up(a *fpValue, n int) *fpValue { return g.onWords("VPSLLQ", n, a.is.by(twoTo(n)), a) }

// cut splits a word at bit n. It takes off the multiple of 2^64 that puts the number in [0, 2^64), and fails if none does.
func (g *fpGraph) cut(w *fpValue, n int) (low exact, high *fpValue) {
	lo, _ := g.span(w.is)
	lo.Quo(lo, twoTo(64))
	wraps := new(big.Int).Div(lo.Num(), lo.Denom())
	w.is = w.is.and(new(big.Rat).Neg(twoTo(64)), exact{"": new(big.Rat).SetInt(wraps)})
	g.inside(w.is, rat(0), twoTo(64), "a word may wrap")
	low = g.unknown("", rat(0), new(big.Rat).Sub(twoTo(n), twoTo(0)))
	return low, g.onWords("VPSRLQ", n, w.is.and(rat(-1), low).by(twoTo(-n)), w)
}

// store writes limb i of the result.
func (g *fpGraph) store(i int, v *fpValue) {
	g.inside(v.is, rat(-fpUnit), rat(fpUnit), "a limb of a result")
	require(v.double && v.grid >= 0, "a limb that is no integer")
	g.write(&fpValue{op: "store", in: []*fpValue{v}, address: byteAt(32*i-128, RDI)})
	g.stored = g.stored.and(twoTo(48*i), v.is)
}

// gives checks that the limbs add up to want modulo p. The factors of the difference have powers of two below, so it is
// a multiple of p if each of them is.
func (g *fpGraph) gives(want exact) {
	for name, c := range g.stored.and(rat(-1), want) {
		require(new(big.Int).Mod(c.Num(), p384).Sign() == 0, "a wrong factor of "+name)
	}
}

func newFPGraph() *fpGraph {
	return &fpGraph{bounds: map[string][2]*big.Rat{"": {twoTo(0), twoTo(0)}}}
}

// fpProduct multiplies by Karatsuba's method, twice over: 36 products of limbs or of their differences.
func fpProduct() *fpGraph {
	g := newFPGraph()
	var a, b []*fpValue
	want := exact{}
	for i := range 8 {
		a = append(a, g.limb(fmt.Sprint("a", i), byteAt(32*i-128, RSI), fpFactor))
		b = append(b, g.limb(fmt.Sprint("b", i), byteAt(32*i-128, RDX), fpFactor))
		for j := range 8 {
			want = want.and(twoTo(48*(i+j)), g.unknown(fmt.Sprint("a", i, "b", j), rat(-fpRoom), rat(fpRoom)))
		}
	}
	g.reduce(g.columns(a, b))
	g.gives(want)
	return g
}

// split gives xy as 2^51·high + low and constants. A difference of four limbs by another is below 16·fpRoom < 2^102.
func (g *fpGraph) split(x, y *fpValue) (low, high *fpValue) {
	xy, start := g.times(x, y), g.number(0x1.8p103)
	h := g.rounded("VFMADD231PD", xy.and(twoTo(0), start.is), 103, y, x, start)
	rest := g.minus(h, g.number(0x1.8p103+0x1.8p52))
	l := g.exactly("VFMSUB231PD", xy.and(rat(-1), rest.is), y, x, rest)
	return g.pattern(l, 52), g.pattern(h, 103)
}

// columns gives 2n words c, with ab = Σ c[k]·2^(48k) but for constants. With halves at z, low products P, high products
// Q and M = (a0 − a1)(b1 − b0), ab = (1 + z)(P + zQ) + zM.
func (g *fpGraph) columns(a, b []*fpValue) []*fpValue {
	if len(a) == 2 {
		l0, h0 := g.split(a[0], b[0])
		l1, h1 := g.split(a[0], b[1])
		l1 = g.add(l1, g.up(h0, 3))
		l, h := g.split(a[1], b[0])
		l1, h1 = g.add(l1, l), g.add(h1, h)
		l2, h2 := g.split(a[1], b[1])
		return []*fpValue{l0, l1, g.add(l2, g.up(h1, 3)), g.up(h2, 3)}
	}
	n := len(a) / 2
	P, Q := g.columns(a[:n], b[:n]), g.columns(a[n:], b[n:])
	c := slices.Concat(P[:n], make([]*fpValue, 2*n), Q[n:])
	for i := range n {
		both := g.add(P[n+i], Q[i])
		c[n+i], c[2*n+i] = g.add(both, P[i]), g.add(both, Q[n+i])
	}
	for k := 15; k >= 12 && n == 4; k-- { // these are complete
		g.fold(c, k)
	}
	var da, db []*fpValue
	for i := range n {
		da, db = append(da, g.minus(a[i], a[n+i])), append(db, g.minus(b[n+i], b[i]))
	}
	for i, m := range g.columns(da, db) {
		c[n+i] = g.add(c[n+i], m)
	}
	return c
}

// fold moves column k down by 2^384 = (1 − 2^32) + (1 + 2^32)·2^96. 2^32·c is its low 16 bits moved up, and the others a
// column higher.
func (g *fpGraph) fold(c []*fpValue, k int) {
	low, high := g.cut(c[k], 16)
	pick := g.word(0x8080_0100_8080_8080) // bytes 0 and 1 of a word to 4 and 5; the next word's are 8 and 9
	pick.address = fpConstant([4]uint64{pick.bits, pick.bits + 0x0808<<32, pick.bits, pick.bits + 0x0808<<32})
	moved := g.onWords("VPSHUFB", nothing, low.by(twoTo(32)), pick, c[k])
	c[k-5] = g.add(c[k-5], high)
	c[k-6] = g.add(c[k-6], g.add(c[k], moved))
	c[k-7] = g.sub(c[k-7], high)
	c[k-8] = g.add(c[k-8], g.sub(c[k], moved))
}

// reduce folds the columns 8 to 11, carries once and stores doubles.
func (g *fpGraph) reduce(c []*fpValue) {
	for k := 11; k >= 8; k-- {
		g.fold(c, k)
	}
	// cut wants words without a sign, so a column, which is within 2^58, is set above its true value by lift. Its carry is
	// then near lift/2^48, and its low bits are near 2^47: centre takes both off. The carry of the top goes to limb 0 times
	// 1 − 2^32, and also to limb 2 times 1 + 2^32. A digit more in each column makes all this a multiple of p.
	const lift, carried = 0x1p59, 0x1p59 / 0x1p48
	centre, lost := [8]float64{0: -carried * 0x1p32, 2: carried * (1 + 0x1p32)}, new(big.Rat)
	var whole [8]*big.Int // of the constants that the columns have so far
	for i := range centre {
		centre[i] += 0x1p47 + carried
		has := c[i].is[""]
		whole[i] = new(big.Int).Div(has.Num(), has.Denom())
		left := new(big.Rat).Sub(new(big.Rat).SetInt(whole[i]), has)
		lost.Add(lost, left.Add(left, rat(centre[i]-lift)).Mul(left, twoTo(48*i)))
	}
	digits := new(big.Int).Mod(lost.Num(), p384)
	split := func(i int) (low, carry *fpValue) {
		w := g.add(c[i], g.word(lift+fpBits(digits, 48*i, 48)-fpBits(whole[i], 0, 64)))
		bits, high := g.cut(w, 48)
		over := g.word(math.Float64bits(0x1.8p52)) // of which the blend takes the upper 16 bits
		return g.onWords("VPBLENDW", 0x88, bits.and(twoTo(0), over.is), over, w), high
	}
	last, top := split(7)
	moved := g.up(top, 32)
	carry := g.sub(top, moved)
	for i := range 8 {
		low, next := last, top
		if i < 7 {
			low, next = split(i)
		}
		if i == 2 {
			carry = g.add(carry, g.add(top, moved))
		}
		g.store(i, g.minus(g.real(g.add(low, carry), 52), g.number(0x1.8p52+centre[i])))
		carry = next
	}
}

// fpCarry takes limbs below 2^53. Adding 1.5·2^100 rounds a limb to a multiple of 2^48, which moves on.
func fpCarry() *fpGraph {
	g := newFPGraph()
	var rest, carry [8]*fpValue
	want, big := exact{}, g.number(0x1.8p100)
	for _, i := range []int{7, 0, 1, 2, 3, 4, 5, 6} {
		x := g.limb(fmt.Sprint("a", i), byteAt(32*i-128, RSI), 0x1p53-1)
		want = want.and(twoTo(48*i), x.is)
		carry[i] = g.minus(g.rounded("VADDPD", x.is.and(twoTo(0), big.is), 100, x, big), big)
		rest[i] = g.minus(x, carry[i])
		take := func(c *fpValue, times float64) {
			rest[i] = g.exactly("VFMADD231PD", rest[i].is.and(rat(times), c.is), g.number(times), c, rest[i])
		}
		if i > 0 && i < 7 {
			take(carry[i-1], 0x1p-48)
		}
		if i == 0 || i == 2 {
			take(carry[7], 0x1p-48+float64(i-1)*0x1p-16)
		}
		if i == 6 {
			i = 7
			take(carry[6], 0x1p-48)
		}
	}
	for i, v := range rest {
		g.store(i, v)
	}
	g.gives(want)
	return g
}

// emit hands out the sixteen registers in one pass. When none is free, the value that is needed last gives way, to the
// spills at BX unless it lies in memory already.
func (g *fpGraph) emit(f *file) {
	var in [16]*fpValue
	var free []Mem
	spilled := 0
	for i, v := range g.values {
		for _, x := range v.in {
			x.uses = append(x.uses, i)
		}
	}
	for now, v := range g.values {
		next := func(x *fpValue, from int) int {
			if i, _ := slices.BinarySearch(x.uses, from); i < len(x.uses) {
				return x.uses[i]
			}
			return never
		}
		take := func() (best int) {
			far := nothing
			for r, x := range in {
				distance := 2 * never
				if x != nil {
					distance = next(x, now)
				}
				if distance > far && !slices.Contains(v.in, x) {
					best, far = r, distance
				}
			}
			if x := in[best]; x != nil {
				if x.reg = nothing; x.address.Base == nil {
					if len(free) == 0 {
						free, spilled = append(free, byteAt(32*spilled-128, RBX)), spilled+1
						require(32*spilled <= fpSpills, "too many spills")
					}
					x.address, free = free[len(free)-1], free[:len(free)-1]
					f.VMOVUPD(y(best), x.address)
				}
			}
			in[best] = nil
			return best
		}
		operand := func(x *fpValue) Op {
			if x.reg == nothing {
				return x.address
			}
			return y(x.reg)
		}
		commutes := v.op == "VPADDQ" || v.op == "VADDPD" || v.onto
		if commutes && v.in[0].reg != nothing && v.in[1].reg == nothing {
			v.in[0], v.in[1] = v.in[1], v.in[0]
		}
		for k, x := range v.in {
			soon := next(x, now+1) < now+fpSoon
			if x.reg == nothing && !(v.onto && k == 2) && (k > 0 || len(v.in) == 1 || soon) {
				r := take()
				f.VMOVUPD(x.address, y(r))
				in[r], x.reg = x, r
			}
		}
		if v.op == "store" {
			f.VMOVUPD(operand(v.in[0]), v.address)
		}
		var list []Op
		if v.imm != nothing && v.imm != 0 {
			list = append(list, U8(v.imm))
		}
		for _, x := range v.in[:len(v.in)-oneIf(v.onto)] {
			list = append(list, operand(x))
		}
		if old := v.in[len(v.in)-1]; v.onto && old.reg != nothing && next(old, now+1) == never {
			v.reg = old.reg
		} else if v.onto {
			v.reg = take()
			f.VMOVUPD(operand(old), y(v.reg))
		}
		for _, x := range v.in {
			if next(x, now+1) == never && x.reg != nothing {
				in[x.reg], x.reg = nil, nothing
			}
		}
		if v.op != "store" {
			if !v.onto {
				v.reg = take()
			}
			in[v.reg] = v
			fpForms[v.op](f, append(list, y(v.reg))...)
		}
		for _, x := range v.in {
			if next(x, now+1) == never && x.op != "" && x.address.Base != nil {
				free, x.address = append(free, x.address), Mem{}
			}
		}
	}
}

// A value that is read again within fpSoon instructions is loaded; fpSpills is the room at BX.
const fpSoon, fpSpills = 24, 1024

var fpForms = map[string]func(*file, ...Op){
	"VADDPD": func(f *file, x ...Op) { f.VADDPD(x...) }, "VSUBPD": func(f *file, x ...Op) { f.VSUBPD(x...) },
	"VFMADD231PD": func(f *file, x ...Op) { f.VFMADD231PD(x...) }, "VFMSUB231PD": func(f *file, x ...Op) { f.VFMSUB231PD(x...) },
	"VPADDQ": func(f *file, x ...Op) { f.VPADDQ(x...) }, "VPSUBQ": func(f *file, x ...Op) { f.VPSUBQ(x...) },
	"VPSLLQ": func(f *file, x ...Op) { f.VPSLLQ(x...) }, "VPSRLQ": func(f *file, x ...Op) { f.VPSRLQ(x...) },
	"VPSHUFB": func(f *file, x ...Op) { f.VPSHUFB(x...) }, "VPBLENDW": func(f *file, x ...Op) { f.VPBLENDW(x[0], x[1], x[2], x[3]) },
}
