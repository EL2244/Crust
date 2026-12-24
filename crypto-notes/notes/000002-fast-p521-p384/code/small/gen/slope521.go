package main

import (
	"cmp"
	"fmt"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The chain of [k]P doubles in 2.5 products and 4.5 squares (chapter 2). For a point (X/Z², Y/Z³) whose tangent has the
// numerator L, the state has ν = −L/2, h = Y², M = ν² and u = M − R, where R = 3Xh; after a doubling X is not kept.
// A prime marks the next state. With S, T and W of slopeFinish, S·T is 8h² − 2(2u + ν)², so Y′ = 8(h² − uν) and
// ν′ = 2Y′ν − 8u². With X′ = 4W/3 and Z′ = 2YZ these belong to −2Q for the point Q: ten doublings give 2^10·Q. Z is brought
// up once for two doublings, by 2C with C = 2·Y0·Y1, and one step late.
//
// The code below is a schedule of these lines by hand. follows holds it to the factors of their products; numbers and
// sums are left to TestTimesAVX2. TestSlopeFormulas compares the lines with the curve.
const (
	// The state of an entry (x, y2 = 2y) on y² = x³ − 3F⁴·x + b·F⁶.
	slopeStart   = "FF = F*F; A ~ 3*FF + 3*x; A = half(A); B = FF - x; ν = A*B; Y0 = half(y2); h = Y0*Y0; X3 = x;"
	slopeTangent = "W = 3*X3; R = h*W;"
	slopeFinish  = "M = ν*ν; u = M - R; W = 2*u + M; S = 2*u + ν + 2*h; T = 4*h - 4*u - 2*ν;"
	slopeHead    = "a = u*u; Y = S*T + 8*a + 2*M;"
	slopeHalf    = "D ~ Y - ν; h = Y*Y; ν = h + M - 8*a - D*D; R = 4*h*W;"
	slopeTwoY    = "E ~ Y1 - Y0; C = H0 + H1 - E*E;"
	slopeNextZ   = "Z = 2*C*Z;"
	// The tenth doubling ends at three times the scale, where X needs no division: (X1, Y1, 2z).
	slopeTenth = "a = u*u; Z = 3*C*Z; z ~ Z; X1 = 12*W; Y1 = S*T + 8*a + 2*M; Y1 = 27*Y1;"
	// The sum of the entry and (X1, Y1, 2z) is (X3, Y0, 2z·H), unless H = 0. Its Z is left to slopeNextZ.
	slopeAdd = `
		zz = 4*z*z
		H = zz*x - X1; C ~ H
		zzz = zz*Z
		HH = H*H
		r = zzz*y2 - Y1
		J = HH*H
		V = HH*X1
		q = 3*V + J - r*r
		X3 = V - q
		w = J*(Y1 + q)
		Y0 = q*(r + J) - w`
	// The line of slope r meets the curve at V, V + J and X3, so the derivative at X3 gives L = q(q + J) − 2·Y0·r, and
	// Y0 + w = q(r + J).
	slopeResume = "h = Y0*Y0; ν = (2*Y0 + q)*(2*Y0 + r - q) - 4*h - Y0 - w; ν = half(ν);"
	slopeEnd    = "Z = F*Z;" // from the curve of the entries back
)

// follows names the lines whose products come next, in their order.
func (c *chain521) follows(text string) {
	require(len(c.due) == 0, "a product is left out")
	for _, l := range formulas(text) {
		require(len(l.names) == 1, "the chain has no lanes")
		for _, t := range l.terms(0) {
			if t.a != nil {
				c.due = append(c.due, fmt.Sprint(t.a, t.b))
			}
		}
	}
}

// inLines has the factors whose places have other names.
var inLines = map[string]string{"y*": "Y", "h*": "h", "H0": "h", "3/2·(F² + x)": "A", "F² − x": "B", "F for F²": "F",
	"4z²": "zz", "4z³": "zzz", "2y": "y2", "H²": "HH", "H for H²": "H", "Y₁ + q": "Y1 + q", "2Y + q": "2*Y0 + q", "2Y + r − q": "2*Y0 + r - q"}

func (c *chain521) takes(a, b string) {
	factor := func(name string) []monomial { return formulas("x ~ " + cmp.Or(inLines[name], name))[0].terms(0) }
	require(len(c.due) > 0 && c.due[0] == fmt.Sprint(factor(a), factor(b)), "not the product of the lines: "+a+" by "+b)
	c.due = c.due[1:]
}

// A chain names its values. Each has a place behind DI for its form as an operand, and one for its words. holds has
// the ranges of both: the first store sets them, unless they are given here since a loop or another caller reads them, and
// later ones have to stay inside.
type chain521 struct {
	*splitter
	place      map[string]int
	holds      map[string]box
	forms      map[string]rune
	size, half int
	byBP       bool // y* and h* are in use
	due        []string
}

// The odd words of Y are raised, so that Y − ν and Y₁ − Y₀ can be squared without a carry; the constant in head takes
// the raise off again.
var raise = map[string]int64{"Y0": 1 << 37, "Y1": 1 << 38}

func oddsUp(b box, by int64) box {
	return b.each(func(i int, e extent) extent { return e.plus(between(by, by).times(between(int64(i%2), int64(i%2)))) })
}

const asWords = " words"

// Both doublings of a pair run the same text, which finds Y and h as y* and h* around BP.
var pairsOfY = []string{"Y0", "H0", "Y1", "H1"}

// around points BP between a Y and its h.
func (c *chain521) around(y string) {
	h := "H" + y[1:]
	c.box(h).within(c.box("h*"))
	c.box("h*").within(c.box(h))
	require(c.as(h, c.forms["h*"]).Disp == c.as(y, c.forms["y*"]).Disp+256, "h does not follow Y")
	c.f.LEAQ(c.slot(y).Offset(128), RBP)
}

func newChain521(f *file) *chain521 {
	c := &chain521{splitter: &splitter{block: &block{f: f, pieces: map[string]int{}}}, place: map[string]int{}, forms: map[string]rune{}}
	for _, name := range pairsOfY {
		c.slot(name)
	}
	fromZero := func(b box) box { return b.each(func(_ int, e extent) extent { return e.or(between(0, 0)) }) }
	difference := closed.each(func(i int, _ extent) extent { return between(-unit58-1<<7*int64(oneIf(i < 5)), unit58+1<<40) })
	c.holds = map[string]box{"S": carried521, "T": carried521.times(2), "W": upTo(unit58-1, 3*unit58+1<<38, unit58-1, 3*unit58-6),
		"Y0": fromZero(oddsUp(closed, raise["Y0"])), "Y1": oddsUp(closed, raise["Y1"]), "Z": closed.times(2), "E": difference, "D": difference,
		"h*": closed, "y*": oddsUp(closed, raise["Y1"]).each(func(i int, e extent) extent { return e.or(between(raise["Y0"]*int64(i%2), raise["Y0"])) })}
	for _, name := range []string{"u", "M" + asWords, "ν", "ν" + asWords, "H0", "H1", "C", "q" + asWords, "r" + asWords, "w" + asWords} {
		c.holds[name] = closed
	}
	for _, name := range []string{"X1", "z", "X1" + asWords, "X3" + asWords, "Y1" + asWords, "Y0" + asWords, "Z" + asWords} {
		c.holds[name] = either
	}
	return c
}

// as is the place of an operand that is written or read in a form, always the same.
func (c *chain521) as(name string, form rune) Mem {
	require(c.forms[name] == 0 || c.forms[name] == form || name == "*", "two forms of "+name)
	c.forms[name] = form
	return c.slot(name)
}

// slot is the place of an operand or of words. Three names stand for places at BP.
func (c *chain521) slot(name string) Mem {
	if m, found := map[string]Mem{"y*": byteAt(-128, RBP), "h*": byteAt(128, RBP), "*": ptr(RBP)}[name]; found {
		return m
	}
	require(!c.byBP || !slices.Contains(pairsOfY, name), "two ways to "+name)
	if _, found := c.place[name]; !found {
		if !strings.HasSuffix(name, asWords) {
			c.place[name], c.size = c.size+128, c.size+256
		} else if c.place[name], c.half = c.half, 0; c.place[name] == 0 { // two share 256 bytes
			c.place[name], c.half, c.size = c.size, c.size+128, c.size+256
		}
	}
	return byteAt(c.place[name], RDI)
}

func (c *chain521) made(name string, b box) {
	if most, found := c.holds[name]; found {
		b.within(most)
	} else if name != "*" {
		c.holds[name] = b
	}
}

func (c *chain521) box(name string) box {
	b, found := c.holds[name]
	require(found, "read before it is written: "+name)
	return b
}

func splitAt(m Mem, b box) split {
	return split{datumAt(m, b.part(0)...), datumAt(m.Offset(32), b.part(1)...), datumAt(m.Offset(64), b.part(2)...)}
}

// value reads words, and keep writes them.
func (c *chain521) value(name string) split {
	x := splitAt(c.slot(name+asWords), c.box(name+asWords))
	if subtracted(name) {
		*x[2].at = c.slot(name).Offset(64)
	}
	return x
}

// subtracted names have word 8 beside their operand, where difference reads it.
func subtracted(name string) bool { return name == "Y0" || name == "ν" }

func (c *chain521) keep(name string, x split) split {
	x = x.each(c.reg)
	c.made(name+asWords, x.box())
	for k, to := range c.value(name) {
		c.put(x[k], *to.at)
	}
	return x
}

// set writes 2^n·x as an operand.
func (c *chain521) set(name string, form rune, x split, n int) split {
	c.made(name, x.box().times(1<<n))
	return c.operand(form, x, n, c.as(name, form))
}

// eight reads eight times the words from an operand.
func (c *chain521) eight(name string, form rune) (x split) {
	for k, at := range timesEight[form] {
		x[k] = datumAt(c.as(name, form).Offset(at), c.box(name).times(8).part(k)...)
	}
	return x
}

// difference writes y − b for a square, from what set has returned for y.
func (c *chain521) difference(name string, y split, b string) {
	m, r := c.as(b, asSquared), c.box(b)
	x := c.less(y, split{datumAt(m.Offset(32), upOf(r[:4], 3)...), datumAt(m.Offset(96), upOf(r[4:8], 3)...), datumAt(m.Offset(64), r[8])})
	got := extents(slices.Concat(x[0].r, x[1].r), func(_ int, e extent) extent { return e.down(3) })
	c.made(name, box(append(got, x[2].r[0])))
	c.toSquare(c.as(name, asSquared), x, nil, nil)
}

// open begins a block. R12 points to an entry, R13 to constants and BP to a slot.
func (c *chain521) open() { c.begin(RBX, RCX, RSI, R8, R9, R10, R11) }
func (c *chain521) unit(name string, doc ...string) {
	c.f.begin("avx2chain521"+name, doc...)
	c.open()
}
func (c *chain521) ret() {
	c.end()
	c.f.RET()
}
func (c *chain521) call(name string) {
	c.f.CALL(unitAt("avx2chain521" + name))
	c.open()
}

func (c *chain521) takeColumns(shift int, r [7][]extent) {
	for i := range c.cols {
		c.cols[i] = c.arrives(columnsIn[i], r[i])
	}
	c.shift = shift
}
func (c *chain521) leaveColumns() {
	for i, x := range c.cols {
		c.leave(x, columnsIn[i])
	}
}

var splitIn = []Physical{Y0, Y1, RAX}

func (c *chain521) takeWords(b box) (x split) {
	for k := range x {
		x[k] = c.arrives(splitIn[k], b.part(k))
	}
	return x
}
func (c *chain521) leaveWords(x split) {
	for k := range x {
		c.leave(c.reg(x[k]), splitIn[k])
	}
}

// mul and sqr call the shared text. The doubling has half of its products in place, where they fill the waits of the
// carries before them.
func (c *chain521) mul(a, b string) {
	c.takes(a, b)
	c.end()
	c.f.LEAQ(c.as(a, asFirst), RSI)
	c.f.LEAQ(c.as(b, asSecond), RBX)
	c.call("mul")
	boxB := c.box(b)
	c.takeColumns(29, columnsOf(c.box(a), &boxB))
}
func (c *chain521) sqr(a string) {
	c.takes(a, a)
	c.end()
	c.f.LEAQ(c.as(a, asSquared), RSI)
	c.call("sqr")
	c.takeColumns(30, columnsOf(c.box(a), nil))
}
func (c *chain521) mulHere(a, b string) {
	c.takes(a, b)
	c.pointers = []Physical{RSI, RBX}
	c.product(c.as(a, asFirst), c.as(b, asSecond), c.box(a), c.box(b))
}
func (c *chain521) sqrHere(a string) {
	c.takes(a, a)
	c.pointers = []Physical{RSI, RBX}
	c.square(c.as(a, asSquared), c.box(a))
}

// The addition shares the text from columns or words to an operand at BP; the words stay.
var endings = []struct {
	name string
	form rune
}{{"close29", asFirst}, {"close29", 0}, {"close30", asFirst}, {"carry", asFirst}, {"carry", asSecond}, {"keep", asSquared}}

func endingName(name string, form rune) string { return strings.TrimSuffix(name+string(form), "\x00") }

// widestColumns bounds the columns that the shared endings take.
func widestColumns(shift int) [7][]extent {
	if b := either.times(2); shift == 29 {
		return columnsOf(either, &b)
	}
	return columnsOf(upTo(unit58+1<<40, unit58+1<<40, unit58+1<<40, unit58+1<<40), nil)
}

func (c *chain521) writeEndings() {
	for _, e := range endings {
		c.unit(endingName(e.name, e.form))
		var x split
		if shift := map[string]int{"close29": 29, "close30": 30}[e.name]; shift != 0 {
			c.takeColumns(shift, widestColumns(shift))
			x = c.close(ending{})
			x.box().within(closed)
		} else if x = c.takeWords(fullWords); e.name == "carry" {
			x = c.carry(x, false)
			x.box().within(carried521)
		}
		if e.form != 0 {
			c.operand(e.form, x, 0, c.slot("*"))
		}
		c.leaveWords(x)
		c.ret()
	}
}

func (c *chain521) share(name string, form rune, to string, got box) split {
	c.end()
	if form != 0 {
		c.f.LEAQ(c.as(to, form), RBP)
		c.made(to, got)
	}
	c.call(endingName(name, form))
	return c.takeWords(got)
}
func (c *chain521) closeTo(to string, form rune) split {
	for i, x := range c.cols {
		extents(x.r, func(l int, e extent) extent { return e.within(widestColumns(c.shift)[i][l]) })
	}
	c.leaveColumns()
	return c.share(map[int]string{29: "close29", 30: "close30"}[c.shift], form, to, closed)
}
func (c *chain521) carryTo(to string, form rune, x split) split {
	x.box().within(fullWords)
	c.leaveWords(x)
	return c.share("carry", form, to, carried521)
}
func (c *chain521) toSquared(to string, x split) split {
	x.box().within(fullWords)
	c.leaveWords(x)
	return c.share("keep", asSquared, to, x.box())
}

// head and finish find a row at R13: the words of a constant, and a shift. point refuses a row that the unit does not list.
type rowAt13 struct {
	w     [9]uint64
	shift int
}

func (c *chain521) point(r rowAt13, listed []rowAt13) {
	require(slices.Contains(listed, r), "a row that the unit has not followed")
	w, shift := r.w, uint64(r.shift)
	c.f.LEAQ(wideWords([]uint64{w[0], w[2], w[4], w[6], w[1], w[3], w[5], w[7], w[8], 0, 0, 0, shift, shift, shift, shift}), R13)
}

func (r rowAt13) box() (b box) {
	for i, w := range r.w {
		n := new(big.Int).SetUint64(w)
		b[i] = extent{n, n}
	}
	return b
}

// upToRows reaches from zero to the largest words of the rows.
func upToRows(list []rowAt13) box {
	return upTo(0, 0, 0, 0).each(func(i int, e extent) extent {
		for _, r := range list {
			e = e.or(r.box()[i])
		}
		return e
	})
}

// aboveR is a multiple of p from which finish takes R, 2^shift times the product. belowRaise is the opposite of the raise of y.
func aboveR(shift int) rowAt13 { return rowAt13{nil521(closed.times(1<<shift), new(big.Int)), shift} }
func belowRaise(y string) rowAt13 {
	extra := between(0, 0)
	for i, e := range oddsUp(upTo(0, 0, 0, 0), raise[y]) {
		extra = extra.plus(e.up(58 * i))
	}
	return rowAt13{w: nil521(upTo(0, 0, 0, 0), extra.hi)}
}
func rowsOfHead() []rowAt13   { return []rowAt13{belowRaise("Y0"), belowRaise("Y1")} }
func rowsOfFinish() []rowAt13 { return []rowAt13{aboveR(2), aboveR(0)} }

// squareU begins the next Y with 8u² + 2M, and returns 8u².
func (c *chain521) squareU(to string, more ...split) split {
	c.sqr("u")
	a8 := c.shifted(c.close(ending{}), 3)
	c.keep(to, c.and(a8, append(more, c.value("M"), c.value("M"))...))
	return a8
}

func (c *chain521) writeDoubling() {
	c.unit("head", "The columns of S·T, and the terms of Y′ and ν′. R13 takes off the raise of Y′.")
	c.follows(slopeHead)
	a8 := c.squareU("Y terms", splitAt(ptr(R13), upToRows(rowsOfHead())))
	c.keep("M − 8u²", c.less(c.and(aboveSquare(c.box("D"), closed.times(8)), c.value("M")), a8))
	c.mulHere("S", "T")
	c.leaveColumns()
	c.ret()

	c.unit("half", "From Y′ and Y′ − ν to the state; BP points between Y′ and h′.")
	c.byBP = true
	c.follows(slopeHalf)
	c.sqr("y*")
	h := c.close(ending{})
	c.set("h*", asFirst, h, 0)
	terms := c.keep("ν terms", c.and(h, c.value("M − 8u²")))
	c.sqrHere("D")
	terms = c.value("ν terms")
	c.set("ν", asSquared, c.keep("ν", c.close(ending{terms: &terms, from: true, fast: true})), 0)
	c.mulHere("h*", "W")
	c.leaveColumns()
	c.end()
	c.point(aboveR(2), rowsOfFinish())
	c.f.JMP(unitAt("avx2chain521finish"))

	c.unit("finish", "From the columns of h·W to M, u, W, S and T. R13 has a multiple of p above R, and the shift from h·W to R.")
	c.follows(slopeFinish)
	w := c.box("W")
	c.takeColumns(29, columnsOf(c.box("h*"), &w))
	R, shift := c.close(ending{}), byteAt(96, R13)
	most := upToRows(rowsOfFinish())
	for _, r := range rowsOfFinish() { // each difference lies between zero and the largest row
		r.box().each(func(i int, e extent) extent { return e.plus(R.box()[i].up(r.shift).negated()) }).within(most)
	}
	for k := range 2 {
		R[k] = c.do("VPSLLVQ", unfollowed(4), shift, R[k])
	}
	R[2] = c.do("SHLXQ", unfollowed(1), c.do("MOVQ", unfollowed(1), shift), R[2])
	word(aboveR(2).w[8]) // nothing reads this constant
	less := splitAt(ptr(R13), most)
	for k := range less {
		R[k].r = naught(len(R[k].r))
		less[k] = c.sub(less[k], R[k])
	}
	c.keep("−R", less)
	c.sqrHere("ν")
	less = c.value("−R")
	u := c.close(ending{terms: &less, fast: true})
	c.set("u", asSquared, u, 0)
	M := c.keep("M", c.close(ending{}))
	u2 := c.shifted(u, 1)
	c.set("W", asSecond, c.evens(c.and(u2, M)), 0)
	h2, v := c.shifted(c.eight("h*", asFirst), -2), c.and(u2, c.value("ν"))
	c.set("S", asFirst, c.carry(c.and(h2, v), false), 0)
	c.set("T", asSecond, c.carry(c.less(c.and(h2, aboveAll(closed.times(3))), v), false), 1)
	c.ret()
	c.byBP = false
}

// tangent ends a state after an addition or at the start, from h, ν and X.
func (c *chain521) tangent() {
	c.follows(slopeTangent)
	c.set("W", asSecond, c.evens(c.thrice(c.value("X3"))), 0)
	c.mul("H0", "W")
	c.leaveColumns()
	c.end()
	c.around("Y0")
	c.point(aboveR(0), rowsOfFinish())
	c.f.JMP(unitAt("avx2chain521finish"))
}

func (c *chain521) writeStart(x, twoY, F func() split) {
	c.unit("start", "The state of the first entry, with Z = 2C·Z for C = 1 and Z = 1/2.")
	c.follows(slopeStart)
	zero := c.zero()
	number := func(n int64) *datum { return c.do("MOVQ", alike4(n, n)[:1], U64(n)) }
	c.set("C", asFirst, split{c.toVector(number(1)), zero, number(0)}, 0)
	c.set("Z", asSecond, split{zero, zero, number(1 << 56)}, 0)
	f := c.carry(F(), false)
	c.set("F", asFirst, f, 0)
	c.set("F for F²", asSquared, f, 0)
	c.keep("X3", c.carry(x(), false))
	c.set("Y0", asSquared, c.keep("Y0", c.carry(c.halve(twoY()), true)), 0)
	c.sqr("F for F²")
	ff := c.close(ending{})
	c.set("F² − x", asSecond, c.carry(c.less(c.and(ff, aboveAll(either)), c.value("X3")), false), 0)
	c.set("3/2·(F² + x)", asFirst, c.carry(c.halve(c.thrice(c.and(ff, c.value("X3")))), false), 0)
	c.mul("3/2·(F² + x)", "F² − x")
	c.set("ν", asSquared, c.keep("ν", c.close(ending{})), 0)
	c.sqr("Y0")
	c.set("H0", asFirst, c.close(ending{}), 0)
	c.tangent()
}

// once makes Y′ and the differences to square, with work on Z in between.
func (c *chain521) once(y string, between func(sqr func(string))) {
	c.point(belowRaise(y), rowsOfHead())
	c.call("head")
	t := c.box("T")
	c.takeColumns(29, columnsOf(c.box("S"), &t))
	terms := c.value("Y terms")
	x := c.close(ending{terms: &terms, fast: true, raise: uint64(raise[y])})
	x.box().within(c.box("y*"))
	x = c.set(y, asSquared, x, 0)
	c.difference("D", x, "ν")
	if y == "Y1" {
		c.difference("E", x, "Y0")
	} else {
		c.put(x[2], *c.value(y)[2].at)
	}
	between(c.sqrHere)
	c.end()
}
func (c *chain521) halfOf(y string) {
	c.around(y)
	c.f.CALL(unitAt("avx2chain521half"))
}

func (c *chain521) twoY(sqr func(string)) {
	c.follows(slopeTwoY)
	sqr("E")
	terms := c.and(c.shifted(c.and(c.eight("H0", asFirst), c.eight("H1", asFirst)), -3), aboveSquare(c.box("E")))
	c.set("C", asFirst, c.close(ending{terms: &terms, from: true}), 0)
}
func (c *chain521) nextZ(func(string)) {
	c.follows(slopeNextZ)
	c.mulHere("C", "Z")
	c.set("Z", asSecond, c.close(ending{}), 1)
}

// In double10 the upper bytes of R14 count.
func (c *chain521) double10() {
	c.f.MOVL(imm32(57+4<<8), R14L)
	c.f.onLine("twice")
	c.once("Y1", c.nextZ)
	c.halfOf("Y1")
	c.f.SUBQ(I32(1<<8), R14)
	c.f.JB(c.f.to("tenth"))
	c.once("Y0", c.twoY)
	c.halfOf("Y0")
	c.f.JMP(c.f.to("twice"))
	c.f.label("tenth")
	c.open()
	c.twoY(c.sqr)
	c.follows(slopeTenth)
	c.squareU("Y₁ terms")
	c.mul("C", "Z")
	c.toSquared("z", c.carryTo("Z", asSecond, c.thrice(c.closeTo("", 0))))
	w8 := c.eight("W", asSecond).each(c.reg)
	c.keep("X1", c.carryTo("X1", asSecond, c.and(w8, c.shifted(w8, -1))))
	c.mul("S", "T")
	terms := c.value("Y₁ terms")
	y3 := c.thrice(c.close(ending{terms: &terms}))
	c.keep("Y1", c.carry(c.and(c.shifted(y3, 3), y3), false))
	c.end()
}

func (c *chain521) writeAdd(x, twoY func() split) {
	c.unit("add", "Adds the entry at R12.")
	c.follows(slopeAdd)
	c.carryTo("x", asSecond, x())
	c.sqr("z")
	c.carryTo("4z²", asFirst, c.shifted(c.close(ending{}), 2))
	c.carryTo("2y", asSecond, twoY())
	c.mul("4z²", "x")
	terms := c.less(aboveAll(either), c.value("X1"))
	H := c.close(ending{terms: &terms})
	c.set("H for H²", asSquared, H, 0)
	c.set("H", asSecond, H, 0)
	c.set("C", asFirst, H, 0)
	c.mul("4z²", "Z")
	c.closeTo("4z³", asFirst)
	c.sqr("H for H²")
	c.closeTo("H²", asFirst)
	c.mul("4z³", "2y")
	terms = c.less(aboveAll(either), c.value("Y1"))
	c.toSquared("r", c.keep("r", c.close(ending{terms: &terms})))
	c.mul("H²", "H")
	c.keep("J", c.closeTo("J", asFirst))
	c.mul("H²", "X1")
	V := c.keep("V", c.closeTo("", 0))
	c.keep("3V + J", c.and(c.thrice(V), c.value("J"), aboveSquare(c.box("r"))))
	c.sqr("r")
	terms = c.value("3V + J")
	q := c.close(ending{terms: &terms, from: true})
	c.set("Y₁ + q", asSecond, c.and(q, c.value("Y1")), 0)
	c.set("q", asFirst, c.keep("q", q), 0)
	c.set("r + J", asSecond, c.and(c.value("r"), c.value("J")), 0)
	c.keep("X3", c.carry(c.less(c.and(aboveAll(closed), c.value("V")), q), false))
	c.mul("J", "Y₁ + q")
	c.keep("w", c.closeTo("", 0))
	c.mul("q", "r + J")
	terms = c.less(aboveAll(closed), c.value("w"))
	c.keep("Y0", c.toSquared("Y0", c.close(ending{terms: &terms, fast: true})))
	c.ret()
}

func (c *chain521) writeResume() {
	c.unit("resume", "The state of the sum that add has left.")
	c.follows(slopeResume)
	Y := c.value("Y0")
	c.carryTo("2Y + q", asFirst, c.and(Y, Y, c.value("q")))
	c.carryTo("2Y + r − q", asSecond, c.less(c.and(aboveAll(closed), c.value("r"), Y, Y), c.value("q")))
	c.sqr("Y0")
	h := c.closeTo("H0", asFirst)
	c.keep("2ν terms", c.less(aboveAll(closed.times(5), either), Y, c.value("w"), c.shifted(h, 2)))
	c.mul("2Y + q", "2Y + r − q")
	terms := c.value("2ν terms")
	c.keep("ν", c.toSquared("ν", c.halve(c.close(ending{terms: &terms, fast: true}))))
	c.tangent()
}

func (c *chain521) writeProducts() {
	c.unit("mul", "The columns of the product of the operands at SI (asFirst) and BX (asSecond); see gen/split521.go.")
	c.begin(RCX, R8, R9, R10, R11)
	c.product(ptr(RSI), ptr(RBX), closed, closed)
	c.leaveColumns()
	c.ret()
	c.unit("sqr", "The columns of the square of the operand at SI.")
	c.begin(RCX, R8, R9, R10, R11)
	c.square(ptr(RSI), closed)
	c.leaveColumns()
	c.ret()
}
