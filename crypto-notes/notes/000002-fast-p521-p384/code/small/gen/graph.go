package main

import (
	"fmt"
	"math"
	"math/bits"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A graph is straight code on vectors of four 64-bit lanes (or eight, the upper like the lower), written without
// registers; emit hands these out. Each value carries the range of each lane, and the generator stops if a sum could
// leave 64 bits or a factor 52. Ranges that rest on an argument and not on the operands' ranges are set by argued.
type graph struct {
	values []*value          // in the order of the text
	given  []*value          // those without an instruction: loads and arrivals
	known  map[string]*value // an instruction on the same operands is written once
	seeds  [][4]int64        // see seed
	halved bool              // see halves.go
	note   string            // a comment for the next instruction
}

type value struct {
	op     string
	imm    int      // an immediate operand, or nothing
	in     []*value // the last may come from memory
	mask   int      // the lanes that are written; the others are those of in[0]
	onto   bool     // the result takes the place of in[0]
	ranges ranges
	upper  ranges // of lanes 4 to 7, in a graph in halves
	time   int    // for rows.flush
	early  bool   // likewise: made at its time, not where it is needed
	note   string
	name   string // for the remark beside an instruction

	graph   *graph
	address Mem  // of a load, a store or a spilled value
	stale   bool // a load whose bytes have been written since
	words   []uint64

	reg, want int   // its register, and the one in which it has to end, or nothing
	to        int   // of leave
	uses      []int // the instructions that read it
	written   bool
}

const nothing = -1

// A span has the least and the greatest number that a lane can hold.
type span struct{ lo, hi int64 }
type ranges [4]span

// pad marks a lane that holds no limb. What is made from it is a pad too, and within refuses it in the place of a limb.
var pad = span{math.MinInt64 + 1, math.MinInt64 + 1}

func unlessPad(f func(a, b span) span) func(a, b span) span {
	return func(a, b span) span {
		if a == pad || b == pad {
			return pad
		}
		return f(a, b)
	}
}

func same(lo, hi int64) ranges { return ranges{{lo, hi}, {lo, hi}, {lo, hi}, {lo, hi}} }

func exactly(x [4]int64) ranges {
	return ranges{{x[0], x[0]}, {x[1], x[1]}, {x[2], x[2]}, {x[3], x[3]}}
}

// given stops the generator if a lane could hold no number.
func (r ranges) given() ranges {
	for _, s := range r {
		require(s.lo <= s.hi, "an empty range")
	}
	return r
}

// An element has a value for each limb.
type element []*value

// Sets of lanes.
const lane0, lane1, lane2, lane3 = 1, 2, 4, 8

func newGraph() *graph { return &graph{known: map[string]*value{}} }

func (g *graph) write(v *value) *value {
	v.graph, v.reg, v.want = g, nothing, nothing
	v.note, g.note = g.note, ""
	for _, x := range v.in {
		if x.stale {
			panic("read after it was overwritten: " + x.address.Asm())
		}
	}
	g.values = append(g.values, v)
	return v
}

// as names a value that has no name yet.
func (v *value) as(format string, args ...any) *value {
	if v.name == "" {
		v.name = strings.ReplaceAll(fmt.Sprintf(format, args...), "-", "−")
	}
	return v
}

// A loaded value has no instruction of its own: emit reads it where it is used.
func (v *value) loaded() bool {
	return v.op == "VMOVDQU64" || v.op == "VPBROADCASTQ" || v.op == "VBROADCASTI64X2" || v.op == "half"
}

// read takes an address, or the words of a constant, which emit places.
func (g *graph) read(op string, address Mem, r ranges, words ...uint64) *value {
	if words == nil {
		comparableAt(address)
	}
	key := fmt.Sprint(op, address.Asm(), words)
	v := g.known[key]
	if v == nil || v.stale {
		v = &value{op: op, graph: g, address: address, words: words, ranges: r.given(), upper: r, reg: nothing, want: nothing}
		g.known[key], g.given = v, append(g.given, v)
	}
	if v.ranges != r {
		panic("two ranges for " + address.Asm())
	}
	return v
}

// comparableAt refuses addresses that store could not compare.
func comparableAt(m Mem) {
	if m.Index != nil || m.Symbol.Name != "" {
		panic("an address with an index or a symbol")
	}
}

// load reads a vector, spread one word into all lanes, and pair two words into the even and the odd lanes.
func (g *graph) load(address Mem, r ranges) *value { return g.read("VMOVDQU64", address, r) }
func (g *graph) spread(address Mem, s span) *value {
	return g.read("VPBROADCASTQ", address, same(s.lo, s.hi))
}
func (g *graph) pair(address Mem, r ranges) *value { return g.read("VBROADCASTI64X2", address, r) }

// store writes a vector. Addresses with different base registers are taken not to overlap: TWICE and STEP store to the
// elements at d, from which the columns of STEP lie apart, and the steps of lanes.go to slots that no operand has.
func (g *graph) store(v *value, to Mem) (s *value) {
	comparableAt(to)
	s = g.write(&value{op: "store", address: to, in: []*value{v}})
	for _, x := range g.given {
		if x.loaded() && x.words == nil {
			x.stale = x.stale || overlap(to, x)
		}
	}
	return s
}

// overlap says whether a vector stored at to meets the bytes of x, a load or a store.
func overlap(to Mem, x *value) bool {
	size := map[string]int{"VMOVDQU64": 8 * lanes, "store": 8 * lanes, "half": 32, "VPBROADCASTQ": 8, "VBROADCASTI64X2": 16}[x.op]
	return x.address.Base == to.Base && x.address.Disp < to.Disp+8*lanes && to.Disp < x.address.Disp+size
}

// arrives is a value that the code before has left in register r. leave puts one where the code behind wants it, in any
// register if r is nothing.
func (g *graph) arrives(r int, s ranges) *value {
	v := &value{op: "arrives", graph: g, reg: r, want: nothing, ranges: s.given()}
	g.given = append(g.given, v)
	return v
}
func (g *graph) leave(v *value, r int) {
	v.want = r
	g.write(&value{op: "leave", in: []*value{v}, to: r})
}

func (g *graph) zero() *value { return g.write(&value{op: "VPXORQ"}) }

// constant has x[l] in lane l.
func (g *graph) constant(x [4]int64) *value {
	op, words := "VMOVDQU64", []uint64{uint64(x[0]), uint64(x[1]), uint64(x[2]), uint64(x[3])}
	if x == all(x[0]) {
		op, words = "VPBROADCASTQ", words[:1]
	} else if paired {
		return g.eight(func(l, _ int) int64 { return x[l] })
	} else if lanes == 8 {
		words = append(words, words...)
	}
	return g.read(op, Mem{}, exactly(x), words...)
}

func all(x int64) [4]int64 { return [4]int64{x, x, x, x} }

// seed is a constant that differs from caller to caller of a shared product, which reads it from a table at AX.
func (g *graph) seed(x [4]int64) *value {
	g.seeds = append(g.seeds, x)
	op := "VMOVDQU64"
	if lanes == 8 { // all lanes are alike there, as check and text require
		op = "VPBROADCASTQ"
	}
	return g.read(op, byteAt(32*len(g.seeds)-32, RAX), exactly(x))
}

// shape lists the instructions and their operands, without ranges.
func (g *graph) shape() (list []string) {
	number := map[*value]int{}
	for _, v := range g.values {
		line := fmt.Sprint(v.op, v.imm, v.mask)
		for _, x := range append(v.in[:len(v.in):len(v.in)], v) {
			if number[x] == 0 {
				number[x] = len(number) + 1
			}
			line += fmt.Sprint(" ", number[x], x.op, x.address.Asm(), x.words)
		}
		list = append(list, line)
	}
	return list
}

// op writes an instruction on a and b, or on b alone if a is nil. In the lanes of mask, f makes the range of the result;
// the others keep old, or a in a blend.
func (g *graph) op(name string, imm, mask int, old, a, b *value, f func(a, b span) span) *value {
	key := fmt.Sprintf("%s %d %d %p %p %p", name, imm, mask, old, a, b)
	if g.known[key] != nil {
		return g.known[key]
	}
	if mask != allLanes && old == nil && name != "VPBLENDMQ" {
		panic("lanes without a value: " + name)
	}
	v := &value{op: name, imm: imm, mask: mask, onto: old != nil}
	f = unlessPad(f)
	for _, x := range []*value{old, a, b} {
		if x != nil {
			v.in = append(v.in, x)
		}
	}
	for l := range v.ranges {
		if has(mask, l) {
			v.ranges[l] = f(v.in[len(v.in)-min(2, len(v.in))].ranges[l], b.ranges[l])
		} else {
			v.ranges[l] = v.in[0].ranges[l]
		}
	}
	for l := range v.upper {
		if !g.halved {
			break
		} else if has(mask, l) && mask != lowHalf {
			v.upper[l] = f(v.in[len(v.in)-min(2, len(v.in))].upper[l], b.upper[l])
		} else {
			v.upper[l] = v.in[0].upper[l]
		}
	}
	g.known[key] = g.write(v)
	return v
}

func checkedAdd(x, y int64) int64 {
	if sum := x + y; sum > x == (y > 0) || y == 0 {
		return sum
	}
	panic("a sum leaves 64 bits")
}

func plus(a, b span) span  { return span{checkedAdd(a.lo, b.lo), checkedAdd(a.hi, b.hi)} }
func minus(a, b span) span { return plus(a, span{checkedAdd(^b.hi, 1), checkedAdd(^b.lo, 1)}) }

func shiftedUp(a span, n int64) span {
	if a.lo<<n>>n != a.lo || a.hi<<n>>n != a.hi {
		panic("a shift leaves 64 bits")
	}
	return span{a.lo << n, a.hi << n}
}

func (g *graph) add(a, b *value) *value { return g.op("VPADDQ", nothing, allLanes, nil, a, b, plus) }
func (g *graph) sub(a, b *value) *value { return g.op("VPSUBQ", nothing, allLanes, nil, a, b, minus) }

// addIn and subIn set some lanes of old to a ± b, and blend takes some lanes of a from b.
func (g *graph) addIn(mask int, old, a, b *value) *value {
	return g.op("VPADDQ", nothing, mask, old, a, b, plus)
}
func (g *graph) subIn(mask int, old, a, b *value) *value {
	return g.op("VPSUBQ", nothing, mask, old, a, b, minus)
}

// negatedIn is p − y in the lanes of a secret mask, and y in the others.
func (g *graph) negatedIn(mask int, p, y *value) *value {
	return g.op("VPSUBQ", nothing, mask, y, p, y, func(p, y span) span { return span{0, max(natural(minus(p, y)).hi, natural(y).hi)} })
}
func (g *graph) blend(mask int, a, b *value) *value {
	return g.op("VPBLENDMQ", nothing, mask, nil, a, b, func(_, b span) span { return b })
}

func (g *graph) shl(a *value, n int) *value {
	return g.op("VPSLLQ", n, allLanes, nil, nil, a, func(_, a span) span { return shiftedUp(a, int64(n)) })
}

// shlEach shifts lane l by n[l].
func (g *graph) shlEach(a *value, n [4]int64) *value {
	return g.op("VPSLLVQ", nothing, allLanes, nil, a, g.constant(n), func(a, n span) span { return shiftedUp(a, n.lo) })
}

// shr shifts a number that is not negative, sar any.
func (g *graph) shr(a *value, n int) *value {
	return g.op("VPSRLQ", n, allLanes, nil, nil, a, func(_, a span) span { return span{natural(a).lo >> n, a.hi >> n} })
}
func (g *graph) sar(a *value, n int) *value {
	return g.op("VPSRAQ", n, allLanes, nil, nil, a, func(_, a span) span { return span{a.lo >> n, a.hi >> n} })
}

func natural(a span) span {
	if a.lo < 0 {
		panic("a number may be negative")
	}
	return a
}

// low is the low n bits of a. lowUnder puts the constant above, a multiple of 2^n, over them.
func (g *graph) low(a *value, n int) *value {
	return g.op("VPANDQ", nothing, allLanes, nil, a, g.constant(all(1<<n-1)), func(_, ones span) span { return span{0, ones.hi} })
}
func (g *graph) lowUnder(a *value, n int, above *value) *value {
	const andOr = 0xea // the truth table of a & ones | above
	return g.op("VPTERNLOGQ", andOr, allLanes, a, g.constant(all(1<<n-1)), above, func(ones, b span) span {
		if b.lo != b.hi || b.lo&ones.hi != 0 {
			panic("not a multiple of 2^n")
		}
		return plus(b, span{0, ones.hi})
	})
}

// mulLow and mulHigh add the low 52 bits of x·y, and the bits above them, to sum.
func (g *graph) mulLow(sum, x, y *value) *value {
	return g.multiply("VPMADD52LUQ", sum, x, y, func(_, _ uint64) uint64 { return 1<<52 - 1 })
}
func (g *graph) mulHigh(sum, x, y *value) *value {
	return g.multiply("VPMADD52HUQ", sum, x, y, func(high, low uint64) uint64 { return high<<12 | low>>52 })
}
func (g *graph) multiply(name string, sum, x, y *value, most func(high, low uint64) uint64) *value {
	product := func(x, y span) span {
		if natural(x).hi >= 1<<52 || natural(y).hi >= 1<<52 {
			panic(fmt.Sprintf("a factor leaves 52 bits: %x, %x", x, y))
		}
		return span{0, int64(most(bits.Mul64(uint64(x.hi), uint64(y.hi))))}
	}
	v := g.op(name, nothing, allLanes, sum, x, y, product)
	for l := range v.ranges {
		v.ranges[l] = plus(product(x.ranges[l], y.ranges[l]), sum.ranges[l])
		if g.halved {
			v.upper[l] = plus(product(x.upper[l], y.upper[l]), sum.upper[l])
		}
	}
	return v
}

// argued gives v a range for which the reason stands at the call.
func argued(v *value, r func(lane int) span) *value {
	for l := range v.ranges {
		v.ranges[l] = r(l)
	}
	v.upper = v.ranges.given()
	return v
}

// sixBytes moves bytes of a by a pattern that clears the upper two of each word.
func (g *graph) sixBytes(mask int, old, a, pattern *value) *value {
	for _, w := range pattern.words {
		require(w>>48&0x8080 == 0x8080, "more than six bytes")
	}
	require(pattern.words != nil && (mask == byteMask || mask == allLanes), "no pattern")
	return argued(g.op("VPSHUFB", nothing, mask, old, a, pattern, unknown), func(int) span { return span{0, 1<<48 - 1} })
}

func unknown(_, _ span) span { return span{math.MinInt64, math.MaxInt64} }

// pick takes lane from[l] of a for lane l. gather does so from the eight lanes of a and b.
func (g *graph) pick(a *value, from [4]int64) *value {
	order := int(from[0] | from[1]<<2 | from[2]<<4 | from[3]<<6)
	var v *value
	if paired {
		v = g.op("VSHUFI64X2", order, allLanes, nil, a, a, unknown)
	} else {
		v = g.op("VPERMQ", order, allLanes, nil, nil, a, unknown)
	}
	for l := range from {
		v.ranges[l], v.upper[l] = a.ranges[from[l]], a.upper[from[l]]
	}
	return v
}
func (g *graph) gather(a, b *value, from [4]int64) *value {
	v := g.op("VPERMT2Q", nothing, allLanes, a, g.constant(from), b, unknown)
	for l, i := range from {
		v.ranges[l] = []*value{a, b}[i/4].ranges[i%4]
	}
	return v
}

// within stops the generator unless limb k of e lies in r(k).
func within(e element, r func(k int) ranges) {
	for k, x := range e {
		for l, s := range r(k) {
			if s != pad && (x.ranges[l].lo < s.lo || x.ranges[l].hi > s.hi) {
				panic(fmt.Sprintf("limb %d, lane %d: %x is not within %x", k, l, x.ranges[l], s))
			}
		}
	}
}
