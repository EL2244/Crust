package main

import (
	"fmt"
	"math/bits"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A graph is straight code on vectors of four 64-bit lanes, written without registers; emit hands these out. Each value
// carries the range of each lane, and the generator stops if a sum could leave 64 bits or a factor 52. Ranges begin
// with fresh and loose (as in planes.go; TestFresh), those of the store before, or those of a loop's state, which is
// checked where a turn ends. They are stated by hand for the columns of times521, for lowM and the carry in fold384,
// for the limbs of times384 and for the choice in sum.
type graph struct {
	values []*value          // in the order of the text
	known  map[string]*value // an instruction on the same operands is written once
	writes map[string]int    // how often each place has been written
	seeds  [][4]int64        // see seed
}

type value struct {
	op     *opcode
	imm    int      // an immediate operand, or nothing
	in     []*value // the last may come from memory
	lanes  int      // the lanes that are written; the others are those of in[0]
	onto   bool     // the result takes the place of in[0]
	ranges ranges

	address Mem    // of a load or a store, or where it is spilled
	place   string // names what several addresses overlap in
	version int    // of the place, for a load

	reg, want int   // its register, and the one in which it has to end, or nothing
	uses      []int // the instructions that read it
}

const nothing = -1

// An opcode has avo's functions for an instruction: as it is, and with one word from memory in all lanes of its last
// operand.
type opcode struct {
	plain, spread func(...Op)
	commutes      bool
}

var (
	vpaddq      = &opcode{VPADDQ, VPADDQ_BCST, true}
	vpsubq      = &opcode{VPSUBQ, VPSUBQ_BCST, false}
	vpandq      = &opcode{VPANDQ, VPANDQ_BCST, true}
	vpternlogq  = &opcode{VPTERNLOGQ, VPTERNLOGQ_BCST, false}
	vpblendmq   = &opcode{VPBLENDMQ, VPBLENDMQ_BCST, false}
	vpmadd52luq = &opcode{VPMADD52LUQ, VPMADD52LUQ_BCST, true}
	vpmadd52huq = &opcode{VPMADD52HUQ, VPMADD52HUQ_BCST, true}
	vpsllq      = &opcode{plain: VPSLLQ}
	vpsrlq      = &opcode{plain: VPSRLQ}
	vpsraq      = &opcode{plain: VPSRAQ}
	vpsllvq     = &opcode{plain: VPSLLVQ}
	vpshrdq     = &opcode{plain: VPSHRDQ, spread: VPSHRDQ_BCST}
	vpshufb     = &opcode{plain: VPSHUFB}
	vpermq      = &opcode{plain: VPERMQ}
	vpermt2q    = &opcode{plain: VPERMT2Q}
	vpxorq      = &opcode{plain: VPXORQ}

	vmovdqu         = &opcode{plain: VMOVDQU64}
	vpbroadcastq    = &opcode{plain: VPBROADCASTQ}
	vbroadcasti64x2 = &opcode{plain: VBROADCASTI64X2}

	stores, arrives, leaves, notes = new(opcode), new(opcode), new(opcode), new(opcode)
)

// A span has the least and the greatest number that a lane can hold.
type span struct{ lo, hi int64 }
type ranges [4]span

func same(lo, hi int64) ranges { return ranges{{lo, hi}, {lo, hi}, {lo, hi}, {lo, hi}} }

// An element has a value for each limb.
type element []*value

// Sets of lanes.
const lane0, lane1, lane2, lane3, allLanes = 1, 2, 4, 8, 15

func has(set, lane int) bool { return set>>lane&1 == 1 }

func newGraph() *graph { return &graph{known: map[string]*value{}, writes: map[string]int{}} }

func (g *graph) write(v *value) *value {
	v.reg, v.want = nothing, nothing
	g.values = append(g.values, v)
	return v
}

// A loaded value has no instruction of its own: emit reads it where it is used.
func (v *value) loaded() bool {
	return v.op == vmovdqu || v.op == vpbroadcastq || v.op == vbroadcasti64x2
}

func (g *graph) read(op *opcode, address Mem, place string, r ranges) *value {
	key := fmt.Sprintf("%p %s %d", op, address.Asm(), g.writes[place])
	if g.known[key] == nil {
		g.known[key] = &value{op: op, address: address, place: place, version: g.writes[place], ranges: r, reg: nothing, want: nothing}
	}
	return g.known[key]
}

// load reads a vector, spread one word into all lanes, and pair two words into the even and the odd lanes.
func (g *graph) load(address Mem, place string, r ranges) *value {
	return g.read(vmovdqu, address, place, r)
}
func (g *graph) spread(address Mem, place string, s span) *value {
	return g.read(vpbroadcastq, address, place, same(s.lo, s.hi))
}
func (g *graph) pair(address Mem, r ranges) *value {
	return g.read(vbroadcasti64x2, address, "", r)
}

func (g *graph) store(v *value, address Mem, place string) {
	g.write(&value{op: stores, address: address, place: place, in: []*value{v}})
	g.writes[place]++
}

// arrives is a value that the code before has left in register r. leave puts one where the code behind wants it, in any
// register if r is nothing.
func (g *graph) arrives(r int, s ranges) *value {
	return &value{op: arrives, reg: r, want: nothing, ranges: s}
}
func (g *graph) leave(v *value, r int) {
	v.want = r
	g.write(&value{op: leaves, in: []*value{v}, imm: r})
}

// note writes a comment.
func (g *graph) note(text string) { g.write(&value{op: notes, place: text}) }

// shape lists the instructions, with their operands by number.
func (g *graph) shape() string {
	var text strings.Builder
	number := map[*value]int{}
	for _, v := range g.values {
		fmt.Fprintf(&text, "\n%p %d %d", v.op, v.imm, v.lanes)
		for _, x := range append(slices.Clone(v.in), v) {
			if number[x] == 0 {
				number[x] = len(number) + 1
			}
			if fmt.Fprint(&text, " ", number[x]); x.loaded() {
				text.WriteString(x.address.Asm())
			}
		}
	}
	return text.String()
}

func (g *graph) zero() *value { return g.write(&value{op: vpxorq}) }

// constant has x[l] in lane l.
func (g *graph) constant(x [4]int64) *value {
	r := ranges{{x[0], x[0]}, {x[1], x[1]}, {x[2], x[2]}, {x[3], x[3]}}
	if x == all(x[0]) {
		return g.read(vpbroadcastq, constant(x[0]), "", r)
	}
	return g.read(vmovdqu, constant(slices.Repeat(x[:], width/4)...), "", r)
}

func all(x int64) [4]int64 { return [4]int64{x, x, x, x} }

// seed is a constant that differs from caller to caller of a shared product, which reads it from a table at AX.
func (g *graph) seed(x [4]int64) *value {
	g.seeds = append(g.seeds, x)
	r := ranges{{x[0], x[0]}, {x[1], x[1]}, {x[2], x[2]}, {x[3], x[3]}}
	if width == 8 {
		if x != all(x[0]) {
			fail("lanes differ: %x", x)
		}
		return g.read(vpbroadcastq, word(RAX, 4*len(g.seeds)-4), "", r)
	}
	return g.read(vmovdqu, word(RAX, 4*len(g.seeds)-4), "", r)
}

// op writes an instruction on a and b, or on b alone if a is nil. In the lanes given, f makes the range of the result; the
// others keep old.
func (g *graph) op(name *opcode, imm, lanes int, old, a, b *value, f func(a, b span) span) *value {
	key := fmt.Sprintf("%p %d %d %p %p %p", name, imm, lanes, old, a, b)
	if g.known[key] != nil {
		return g.known[key]
	}
	v := &value{op: name, imm: imm, lanes: lanes, onto: old != nil}
	for _, x := range []*value{old, a, b} {
		if x != nil {
			v.in = append(v.in, x)
		}
	}
	for l := range v.ranges {
		if has(lanes, l) {
			v.ranges[l] = f(v.in[len(v.in)-min(2, len(v.in))].ranges[l], b.ranges[l])
		} else {
			v.ranges[l] = v.in[0].ranges[l]
		}
	}
	g.known[key] = g.write(v)
	return v
}

func checkedAdd(x, y int64) int64 {
	if sum := x + y; sum > x == (y > 0) || y == 0 {
		return sum
	}
	fail("%x + %x leaves 64 bits", x, y)
	return 0
}

func plus(a, b span) span  { return span{checkedAdd(a.lo, b.lo), checkedAdd(a.hi, b.hi)} }
func minus(a, b span) span { return span{checkedAdd(a.lo, -b.hi), checkedAdd(a.hi, -b.lo)} }

func shiftedUp(a span, n int64) span {
	if max(-a.lo, a.hi)>>(63-n) != 0 {
		fail("%x << %d leaves 64 bits", a, n)
	}
	return span{a.lo << n, a.hi << n}
}

func (g *graph) add(a, b *value) *value { return g.op(vpaddq, nothing, allLanes, nil, a, b, plus) }
func (g *graph) sub(a, b *value) *value { return g.op(vpsubq, nothing, allLanes, nil, a, b, minus) }

// addIn and subIn set some lanes of old to a ± b, and blend takes some lanes of a from b.
func (g *graph) addIn(lanes int, old, a, b *value) *value {
	return g.op(vpaddq, nothing, lanes, old, a, b, plus)
}
func (g *graph) subIn(lanes int, old, a, b *value) *value {
	return g.op(vpsubq, nothing, lanes, old, a, b, minus)
}
func (g *graph) blend(lanes int, a, b *value) *value {
	return g.op(vpblendmq, nothing, lanes, nil, a, b, func(_, b span) span { return b })
}

func (g *graph) shl(a *value, n int) *value {
	return g.op(vpsllq, n, allLanes, nil, nil, a, func(_, a span) span { return shiftedUp(a, int64(n)) })
}

// shlEach shifts lane l by n[l].
func (g *graph) shlEach(a *value, n [4]int64) *value {
	return g.op(vpsllvq, nothing, allLanes, nil, a, g.constant(n), func(a, n span) span { return shiftedUp(a, n.lo) })
}

// shr shifts a number that is not negative, sar any.
func (g *graph) shr(a *value, n int) *value {
	return g.op(vpsrlq, n, allLanes, nil, nil, a, func(_, a span) span { return span{natural(a).lo >> n, a.hi >> n} })
}
func (g *graph) sar(a *value, n int) *value {
	return g.op(vpsraq, n, allLanes, nil, nil, a, func(_, a span) span { return span{a.lo >> n, a.hi >> n} })
}

func natural(a span) span {
	if a.lo < 0 {
		fail("%x may be negative", a)
	}
	return a
}

// low is the low n bits of a. lowUnder puts the constant above, a multiple of 2^n, over them.
func (g *graph) low(a *value, n int) *value {
	return g.op(vpandq, nothing, allLanes, nil, a, g.constant(all(1<<n-1)), func(_, ones span) span { return span{0, ones.hi} })
}
func (g *graph) lowUnder(a *value, n int, above *value) *value {
	const andOr = 0xea
	return g.op(vpternlogq, andOr, allLanes, a, g.constant(all(1<<n-1)), above, func(ones, b span) span {
		if b.lo != b.hi || natural(b).lo&ones.hi != 0 {
			fail("%x is no multiple of 2^%d", b, n)
		}
		return span{b.lo, b.lo + ones.hi}
	})
}

// mulLow and mulHigh add the low 52 bits of x·y, and the bits above them, to sum.
func (g *graph) mulLow(sum, x, y *value) *value {
	return g.multiply(vpmadd52luq, sum, x, y, func(_, _ uint64) uint64 { return 1<<52 - 1 })
}
func (g *graph) mulHigh(sum, x, y *value) *value {
	return g.multiply(vpmadd52huq, sum, x, y, func(high, low uint64) uint64 { return high<<12 | low>>52 })
}
func (g *graph) multiply(name *opcode, sum, x, y *value, most func(high, low uint64) uint64) *value {
	lane := 0
	return g.op(name, nothing, allLanes, sum, x, y, func(x, y span) span {
		if natural(x).hi >= 1<<52 || natural(y).hi >= 1<<52 {
			fail("a factor leaves 52 bits: %x, %x", x, y)
		}
		lane++
		return plus(sum.ranges[lane-1], span{0, int64(most(bits.Mul64(uint64(x.hi), uint64(y.hi))))})
	})
}

// products counts the halves of products that are left in a sum of such, after those that cancel.
func (v *value) products() (n int) {
	terms := map[*value]int{}
	var walk func(v *value, sign int)
	walk = func(v *value, sign int) {
		switch v.op {
		case vpaddq, vpsubq:
			if v.lanes != allLanes {
				fail("a sum in some lanes")
			}
			walk(v.in[0], sign)
			walk(v.in[1], map[*opcode]int{vpaddq: sign, vpsubq: -sign}[v.op])
		case vpmadd52luq, vpmadd52huq:
			walk(v.in[0], sign)
			terms[v] += sign
		default:
			if !v.loaded() && v.op != vpxorq {
				fail("not a sum of products")
			}
		}
	}
	walk(v, 1)
	for _, times := range terms {
		n += max(times, -times)
	}
	return n
}

// pick takes lane from[l] of a for lane l. gather does so from the eight lanes of a and b.
func (g *graph) pick(a *value, from [4]int64) *value {
	order := int(from[0] | from[1]<<2 | from[2]<<4 | from[3]<<6)
	v := g.op(vpermq, order, allLanes, nil, nil, a, func(_, _ span) span { return span{} })
	for l := range from {
		v.ranges[l] = a.ranges[from[l]]
	}
	return v
}
func (g *graph) gather(a, b *value, from [4]int64) *value {
	v := g.op(vpermt2q, nothing, allLanes, a, g.constant(from), b, func(_, _ span) span { return span{} })
	for l, i := range from {
		v.ranges[l] = []*value{a, b}[i/4].ranges[i%4]
	}
	return v
}

// within stops the generator unless limb k of e lies in r(k).
func within(e element, r func(k int) ranges) {
	for k, x := range e {
		for l, s := range r(k) {
			if x.ranges[l].lo < s.lo || x.ranges[l].hi > s.hi {
				fail("limb %d, lane %d: %x is not within %x", k, l, x.ranges[l], s)
			}
		}
	}
}
