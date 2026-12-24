package main

import (
	"math/big"
	"os"

	. "github.com/mmcloughlin/avo/reg"
)

// Layouts of [k]P on P-384 from the kernels of gen/split384.go, to which routine.patch gives these parameters. A column
// is the sum of one odd digit of so many bits for each base 2^b·P, and width doublings lie between columns. The doublings
// up to the last base run in the slope plane, the others on the chain.
type timesShape struct {
	symbol       string
	bases        []int
	digit, width int
	special      *big.Int // the odd scalar whose last addition meets equal points, or zero
}

var shapes384 = []*timesShape{
	{"fastp384_times", []int{0, 96, 192, 288}, 4, 4, nil},
	{"fastp384_times_two", []int{0, 4, 192, 196}, 4, 8, nil},
	{"fastp384_times_merged", []int{0, 4, 8, 12}, 4, 16, nil},
	{"fastp384_times_table", []int{0}, 6, 6, nil},
}
var shape *timesShape // the one that is being written

// signed384 bounds a limb of 2y in a column: a product, or 2p less one.
var signed384 = span{0, 2<<48 + 1<<44}

func init() {
	for _, s := range shapes384 {
		lanes384.routines = append(lanes384.routines, func(f *file) {
			shape = s
			tablesAt384 = columnsAt384 + 128*s.columns()
			slotsAt384 = tablesAt384 + 4096
			s.check()
			f.note("exceptional scalar %096x", s.special)
			if os.Getenv("SPOIL") != "" { // the control: it is left alone
				s.special = new(big.Int)
			}
			times384Routine(f)
		})
	}
}

func (s *timesShape) columns() int { return 384 / (s.digit * len(s.bases)) }

// check is noStepFails384 for the shape, and finds its exceptional scalar.
func (s *timesShape) check() {
	n := lanes384.group
	places := func(bases []int, columns int) (list []int) {
		for _, b := range bases {
			for i := range s.digit * columns {
				list = append(list, b+i/s.digit*s.width+i%s.digit)
			}
		}
		return list
	}
	for j := 0; j+2 <= len(s.bases); j += 2 {
		signs{places(s.bases[j:j+2], 1)}.neverZero(n)
	}
	for columns := 1; columns < s.columns(); columns++ {
		signs{places(s.bases, columns)}.neverZero(n)
	}
	s.special = new(big.Int)
	for _, t := range lastSums(places(s.bases, s.columns()), places(s.bases, 1), n) {
		if t.Sign() >= 0 && t.Cmp(n) < 0 {
			require(s.special.Sign() == 0, "two exceptional scalars")
			s.special = t
		}
	}
}

// runs has the doublings in the plane behind each state that is kept.
func (s *timesShape) runs() (list []int) {
	if len(s.bases) == 1 {
		return []int{3, 0}
	}
	for j, b := range s.bases {
		list = append(list, 1, 1, append(s.bases, b+2)[min(j+1, 4)]-b-2)
	}
	return list
}

// digits has in the low bits of lane l the signs for base j and column 4v + l.
func (s *timesShape) digits(g *graph, j, v int) *value {
	at := s.bases[j] + 4*v*s.width
	var down [4]int64
	for l := range down {
		down[l] = int64(at%8 + l*s.width + 1)
	}
	return g.op("VPSRLVQ", nothing, allLanes, nil, g.spread(byteAt(oddAt+at/8, RSP), anyLanes[0]), g.constant(down), unknown)
}

// lanes writes what goes before the steps in lanes, and returns these, the scale Z of the columns and Z².
func (s *timesShape) lanes(f *file, g line384, masks *maskSet) (*program, []*laneStep, *waiting, *waiting) {
	if len(s.bases) > 1 {
		return columnLanes(f, g, masks)
	}
	m := &program{laneField: lanes384, slotsAt: slotsAt384, fence: 3, paced: true}
	var a plane384
	for l, x := range []*sum{&a.s, &a.eta, &a.t, &a.H} { // the states for P and 8P, in turn
		*x = m.given(columnsAt384+512+256*l, func(k int) span { return ifma384.twice.state(k)[l] })
	}
	for k := range 8 {
		state := func(j int) *value { return g.load(byteAt(columnsAt384+256*j+32*k, RSP), ifma384.twice.state(k)) }
		for l, x := range g.turn([4]*value{state(0), state(1), state(0), state(1)}) {
			g.store(x, byteAt(columnsAt384+512+256*l+32*k, RSP))
		}
	}
	g.emit(f, masks)
	sixBitDigits(f)
	table, Z := m.table32(a)
	u := m.sqr(Z)[0].waiting
	steps := paths(m.order(append(table, u)...))
	for v := range 16 {
		steps = append(steps, m.lookWindows(table, v))
	}
	return m, steps, Z[0].waiting, u
}

// less is a·b − c and sqrLess is a² − c, each in one step.
func (m *program) less(a, b, c sum) sum { return m.multiply("lessmul", a, b, c) }
func (m *program) sqrLess(a, c sum) sum { return m.multiply("sqrless", a, c) }

// table32 returns x and then n = 2y of the odd multiples, (16j + 2k + 1)·P in lane j of element k, at the scale Z. First
// two lanes follow P and two 8P up to seven times the point (catalogue, plane-odd-multiples-7, in the terms of odd384);
// then lane j adds ±1, ±3, ±5, ±7 to 8·(2j + 1): 59 products on four lanes.
func (m *program) table32(a plane384) (table []*waiting, Z sum) {
	pair := func(a, b sum) sum { return a.only(lane0 | lane1).and(b.only(lane2 | lane3)) }
	low, high := func(a sum) sum { return a.from(0, 1, 0, 1) }, func(a sum) sum { return a.from(2, 3, 2, 3) }
	s, t, w := a.s, a.t, m.carried(a.w())
	l := m.carried(a.H.and(t))
	r1 := m.mul(pair(s, l), pair(t.by(4), l))         // A = 4st, l²
	r2 := m.mul(pair(t.by(4), s.by(4)), pair(a.H, w)) // B = 4t(w + s), C = 4sw
	r3 := m.mul(pair(a.eta, low(r1)), pair(a.eta, t)) // η², At
	r4 := m.mul(pair(s, w.less(t)), low(r2))          // Y1/3, Y3/3
	D, X1 := low(r2).less(high(r2)), m.carried(low(r1).and(high(r1)))
	X13, X4 := pair(X1, X1.less(low(r2).by(3))), m.carried(X1.less(high(r2).by(3)))
	r5 := m.mul(pair(m.carried(s.less(w).less(t)), r2), pair(high(r2).less(r1), D)) // Y4/3 + At, CD
	r6 := m.mul(pair(r3, X1), pair(m.carried(a.eta.by(3)).by(2), X1))               // 6η³, X1²
	r7 := m.mul(pair(r6, low(r4).by(3)), pair(s.by(4), l))                          // v, l·Y1
	G := m.mul(high(r6).less(high(r7).by(2)), high(r5))                             // K·CD
	r9 := m.mul(pair(r7, G), G.from(1, 0, 1, 0))                                    // v·G′, and the scale G·G′
	r10 := m.mul(low(r9), pair(high(r5), D))                                        // F, F/C
	r11 := m.mul(pair(r10.by(3), low(r9)), pair(r10, r2))                           // 3F², F/D
	Y4 := m.carried(low(r5).less(high(r3)))
	slope := m.mul(pair(r4.less(Y4), Y4.less(r4)), pair(high(r10), r11).by(3))
	r13 := m.mul(pair(r10.by(3), X4), low(r11)) // 9F³, x4
	x13, y13 := m.mul(X13, low(r11)), m.mul(r4.by(3), low(r13))
	x57 := m.sqrLess(slope, high(r13).and(x13))
	y57 := m.less(x13.less(x57), slope, y13)

	part := func(a, b sum, i int64) sum { return m.carried(pair(a.from(i, i+2, i, i+2), b.from(i, i+2, i, i+2))) }
	xc, yc, xo, yo := part(x13, x57, 1), part(y13, y57, 1), part(x13, x57, 0), part(y13, y57, 0) // centres, and what is added
	var d [4]sum
	for j := range d {
		d[j] = xc.less(xo.lane(int64(j)))
	}
	p0, p1 := m.mul(d[0], d[1]), m.mul(d[2], d[3])
	all := m.mul(p0, p1)
	_, others := m.across(all)
	F, q0, q1 := m.mul(others, all), m.mul(others, p1), m.mul(others, p0)
	e := []sum{m.mul(q0, d[1]), m.mul(q0, d[0]), m.mul(q1, d[3]), m.mul(q1, d[2])}
	f2 := m.sqr(F)
	xs, xe, ne := m.mul(xc, f2), m.mul(xo, f2), m.mul(yo.by(2), m.mul(f2, F))
	table = make([]*waiting, 16)
	for k := range 8 {
		j, sign := int64(max(k-4, 3-k)), int64(2*(k/4)-1)
		slope := m.mul(yc.less(yo.lane(j).by(sign)), e[j])
		x := m.sqrLess(slope, xs.and(xe.lane(j)))
		n := m.less(xe.lane(j).less(x).by(2), slope, ne.lane(j).by(sign))
		table[k], table[8+k] = x[0].waiting, n[0].waiting
	}
	for i, x := range table {
		x.place = tablesAt384 + 256*i
	}
	return table, m.mul(r9.lane(2), F)
}

// sixBitDigits writes for four windows at a time the row i = (|d| − 1)/2 as i >> 3 | i << 2, and masks for negation.
func sixBitDigits(f *file) {
	const xnorAnd, xor3, or = 0x82, 0x96, 0xfc
	g, masks := newGraph(), maskSet{}
	for v := range 16 {
		var turn [4]int64
		for l := range turn {
			turn[l] = int64(oneIf(turned384(4*v+l))) - 1
		}
		x := shape.digits(g, 0, v)
		top := g.op("VPSRAQ", 63, allLanes, nil, nil, g.op("VPSLLQ", 58, allLanes, nil, nil, x, unknown), unknown)
		i := argued(logic(g, xnorAnd, x, top, g.constant(all(31))), func(int) span { return span{0, 31} })
		g.store(logic(g, or, g.shr(i, 3), g.shl(i, 2), i), byteAt(digitsAt384+64*v, RSP))
		g.store(logic(g, xor3, top, g.constant(turn), g.spread(byteAt(evenAt, RSP), anyLanes[0])), byteAt(digitsAt384+64*v+32, RSP))
	}
	g.emit(f, &masks)
}

// lookWindows reads all of the table at CX for four windows, and writes their entries as rows, the top one first. A
// permutation picks among eight words, and the masks K3 and K4 among four permutations. n is negated under K1.
func (m *program) lookWindows(table []*waiting, v int) *laneStep {
	s, two := &laneStep{laneField: m.laneField, kind: "look", after: table}, near384(2)
	s.point = func(f *file) {
		if v == 0 {
			f.label("look")
		}
		f.LEAQ(byteAt(tablesAt384, RSP), RCX)
		f.LEAQ(byteAt(digitsAt384+64*v, RSP), R8)
	}
	s.own = func(f *file, t *graph) {
		g := &rows{graph: t}
		f.VMOVDQU(byteAt(32, R8), Y0)
		f.VPMOVQ2M(Y0, kreg(1))
		f.VMOVDQU(ptr(R8), Y0)
		f.VPTESTMQ(wideWords([]uint64{8, 8, 8, 8}), Y0, kreg(3))
		f.VPTESTMQ(wideWords([]uint64{16, 16, 16, 16}), Y0, kreg(4))
		row := g.load(byteAt(0, R8), same(0, 127))
		for q := range 4 {
			var limb [4]*value
			for h := range limb {
				k := q%2 + 2*h
				eight := func(i int) *value {
					at := func(e int) *value { return g.load(byteAt(2048*(q/2)+256*e+32*k, RCX), m.allFresh(k)) }
					return g.op("VPERMT2Q", nothing, allLanes, at(2*i), row, at(2*i+1), func(_, b span) span { return b })
				}
				limb[h] = g.blend(secret(2), g.blend(secret(1), eight(0), eight(1)), g.blend(secret(1), eight(2), eight(3)))
				if q >= 2 {
					limb[h] = g.negatedIn(ownMask, g.constant(all(two[k])), limb[h])
					within(element{limb[h]}, func(int) ranges { return same(signed384.lo, signed384.hi) })
				}
			}
			for l, x := range g.turn(limb) {
				g.store(x, byteAt(128*(3-l)+32*q, RDI))
			}
		}
	}
	s.gives(fresh384)[0].place = columnsAt384 + 512*(15-v)
	return s
}
