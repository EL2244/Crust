package main

import (
	"slices"

	. "github.com/mmcloughlin/avo/operand"
)

// A graph in halves works on eight lanes whose upper four differ from the lower: upper has their ranges. Sets of lanes
// hold for both halves, but lowHalf for the lower alone.
const lowHalf = 4<<8 | allLanes

// If paired, the two halves of lane l lie side by side, in the words 2l and 2l + 1, so that moves between halves stay
// within 128 bits.
var paired bool

func halvedGraph() *graph {
	g := newGraph()
	g.halved = true
	return g
}

// half has the ranges of the lower (0) or the upper (1) lanes.
func (v *value) half(h int) *ranges {
	if h == 0 {
		return &v.ranges
	}
	return &v.upper
}

// eight is a constant with x(lane, half).
func (g *graph) eight(x func(l, h int) int64) *value {
	var r [2][4]int64
	var words []uint64
	for h := range r {
		for l := range 4 {
			r[h][l] = x(l, h)
			words = append(words, uint64(r[h][l]))
		}
	}
	if paired {
		for i := range words {
			words[i] = uint64(r[i%2][i/2])
		}
	}
	if r[0] == r[1] && r[0] == all(r[0][0]) {
		return g.constant(r[0])
	}
	v := g.read("VMOVDQU64", Mem{}, exactly(r[0]), words...)
	v.upper = exactly(r[1])
	return v
}

// whole reads eight words, and four the lower half alone, which leaves zeros above.
func (g *graph) whole(address Mem, low, high ranges) *value {
	v := g.load(address, low)
	v.upper = high.given()
	return v
}
func (g *graph) four(address Mem, r ranges) *value {
	v := g.read("half", address, r)
	v.upper = ranges{}
	return v
}

// above puts four words from memory over the lower half of a.
func (g *graph) above(a *value, address Mem, r ranges) *value {
	v := g.op("VINSERTI64X4", 1, allLanes, nil, a, g.four(address, r), unknown)
	v.ranges, v.upper = a.ranges, r
	return v
}

// halves makes a vector of half i of a and half j of b, or zeros if b is nil.
func (g *graph) halves(a *value, i int, b *value, j int) (v *value) {
	switch {
	case b == nil:
		require(i == 1, "the upper half only")
		v = g.op("VPSRLDQ", 8, allLanes, nil, nil, a, unknown)
		v.ranges, v.upper = a.upper, ranges{}
		return v
	case a == b:
		v = g.op("VPSHUFD", 0x44+i*0x0a+j*0xa0, allLanes, nil, nil, a, unknown)
	default:
		require(i == j, "no such move")
		v = g.op([]string{"VPUNPCKLQDQ", "VPUNPCKHQDQ"}[i], nothing, allLanes, nil, a, b, unknown)
	}
	v.ranges, v.upper = *a.half(i), *b.half(j)
	return v
}

var zenLatency = map[string]int{"VPMADD52LUQ": 4, "VPMADD52HUQ": 4, "VPERMQ": 4, "store": 11, "VALIGNQ": 5, "VSHUFI64X2": 5,
	"VINSERTI64X4": 5, "VPERMQ by": 5, "VPERMT2Q": 5}
var zenWindow = 32

const zenPorts, zenSimple = 4, 2

// schedule orders the instructions for Zen 5. Each cycle takes, of the first instructions not yet written, those that
// are ready and have the longest way to the end. Products and moves across lanes have two pipes each, one of them in
// common. Reads and stores of the same bytes keep their order. The numbers bear on speed alone.
func (g *graph) schedule(unit string) {
	wait := func(x *value) int { return max(zenLatency[x.op], zenSimple) }
	before, way, done := g.needs(), map[*value]int{}, map[*value]int{}
	for _, v := range slices.Backward(g.values) {
		for _, x := range before[v] {
			way[x] = max(way[x], way[v]+wait(x))
		}
	}
	var left, list []*value // first each value where a product or a store needs it
	var visit func(v *value)
	visit = func(v *value) {
		if !slices.Contains(left, v) {
			for _, x := range before[v] {
				visit(x)
			}
			left = append(left, v)
		}
	}
	for _, v := range g.values {
		if v.op[2] == 'M' || v.op[0] != 'V' {
			visit(v)
		}
	}
	for cycle := 0; len(left) > 0; cycle++ {
		for ports, products, moves := zenPorts, 2, 2; ports > 0; {
			best := nothing
			for i, v := range left[:min(zenWindow, len(left))] {
				ready := zenLatency[v.op] < 4 || v.op == "store" ||
					products+moves > 1 && (v.op[2] == 'M' && products > 0 || v.op[2] != 'M' && moves > 0)
				for _, x := range before[v] {
					at, ok := done[x]
					ready = ready && ok && at+wait(x) <= cycle
				}
				if ready && (v.op != "leave" || i == 0) && (best < 0 || way[v] > way[left[best]]) {
					best = i
				}
			}
			if best < 0 {
				break
			}
			v := left[best]
			done[v], list, left = cycle, append(list, v), slices.Delete(left, best, best+1)
			if v.op[0] == 'V' && v.op != "VPXORQ" {
				if ports--; v.op[2] == 'M' {
					products--
				} else if zenLatency[v.op] >= 4 {
					moves--
				}
			}
		}
	}
	g.values = list
}

// flush writes the graph in the order of schedule. set has the masks that are loaded.
func (g *graph) flush(f *file, set *maskSet) {
	g.schedule(f.unit)
	g.emit(f, set)
	g.halved = true
}

// needs lists for each instruction those that have to stand before it.
func (g *graph) needs() map[*value][]*value {
	before := map[*value][]*value{}
	touches := func(s, v *value) bool { // v reads or writes what s stores
		return v.op == "store" && overlap(s.address, v) ||
			slices.ContainsFunc(v.in, func(x *value) bool { return x.loaded() && x.words == nil && overlap(s.address, x) })
	}
	for i, v := range g.values {
		before[v] = slices.DeleteFunc(slices.Clone(v.in), func(x *value) bool { return x.loaded() || x.op == "arrives" })
		for _, x := range g.values[:i] {
			if x.op == "store" && touches(x, v) || v.op == "store" && touches(v, x) {
				before[v] = append(before[v], x)
			}
		}
	}
	return before
}
