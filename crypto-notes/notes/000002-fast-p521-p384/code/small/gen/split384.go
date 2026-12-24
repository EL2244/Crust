package main

import (
	"crypto/elliptic"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]P on P-384 by a run-time comb with four bases (chapters 4 and 6). Of k and n − k one is odd, m = Σ ±2^i over
// i < 384, with the signs in the bits of (m − 1)/2 + 2^383. Four signs make an odd digit, and column c < 24 is
// Σ d[24j + c]·P[j] for P[j] = 2^(96j)·P. 290 doublings in the slope plane pass the P[j], each gives a table of odd multiples, the
// columns are added up in lanes (columns384.go), and a chain of four doublings and an addition a column ends it
// (rows384.go).
//
// The caller gives 0 < k < n and a point of the curve with z ≠ 0. P has the order n, so a doubling fails only at zero
// (the plane also for points of order 2, 3 or 4), and a sum if its points are equal or opposite. Tables add ±1 or ±3 to 4
// or 12. For the columns and the chain noStepFails384 goes through all signs: one case is left, equal points in the last
// addition for m = special384, which takes a doubling in its place. The theorems are times384.certified and
// timesFlow_correct in proofs/NistP/Routines/Ifma384.
var special384 = func() *big.Int {
	x := new(big.Int).Set(elliptic.P384().Params().N)
	for j, d := range []int64{6, 6, 30, 30} {
		x.Sub(x, new(big.Int).Lsh(big.NewInt(d), uint(96*j)))
	}
	return x
}()

func noStepFails384(special *big.Int) {
	n := lanes384.group
	places := func(parts []int, count int) (list []int) { // the lowest of each part
		for _, j := range parts {
			for i := range count {
				list = append(list, 96*j+i)
			}
		}
		return list
	}
	all := []int{0, 1, 2, 3}
	signs{places(all[:2], 4)}.neverZero(n)   // two parts; the others are 2^192 times these
	for count := 4; count < 96; count += 4 { // a column; then the state, and before it 16 times the state ± a column
		signs{places(all, count)}.neverZero(n)
	}
	for _, t := range lastSums(places(all, 96), places(all, 4), n) {
		require(t.Sign() < 0 || t.Cmp(n) >= 0 || t.Cmp(special) == 0, "the last addition can fail")
	}
}

// The frame, in bytes. The loop in the plane, the digits and the rows of the chain follow each other in one place, as do
// the states and the columns, and the states by lanes and the tables.
const (
	oddAt, evenAt, specialAt, digitsAt384 = 0, 64, 96, 128
	columnsAt384                          = digitsAt384 + max(512, 6*256, 2*64*lineRows)
	tablesAt384                           = columnsAt384 + max(12*256, 24*128)
	slotsAt384                            = tablesAt384 + max(12*256, 4*1024)
)

// logic has bit 4a + 2b + c of the table.
func logic(g *graph, table int, a, b, c *value) *value {
	return g.op("VPTERNLOGQ", table, allLanes, a, b, c, unknown)
}

// splitScalar writes m with a word 1 above it, and the masks for even k and for special384.
func splitScalar(f *file) {
	const xor, and, xorOr, or = 0x3c, 0xc0, 0xbe, 0xfc
	words := func(x *big.Int, from int) (w [4]int64) {
		for i := range w {
			w[i] = int64(new(big.Int).Rsh(x, uint(64*(from+i))).Uint64())
		}
		return w
	}
	g, masks := newGraph(), maskSet{}
	even := g.sub(g.low(g.spread(ptr(RSI), anyLanes[0]), 1), g.constant(all(1)))
	g.store(even, byteAt(evenAt, RSP))
	more := new(big.Int).Add(elliptic.P384().Params().N, big.NewInt(1))
	for _, i := range []int{0, 2} { // n − k is ~k + n + 1
		g.store(logic(g, xor, g.load(at(i, RSI), anyLanes), even, even), byteAt(oddAt+8*i, RSP))
		g.store(logic(g, and, even, g.constant(words(more, i)), even), byteAt(digitsAt384+8*i, RSP))
	}
	g.emit(f, &masks)
	clear32(f, RAX)
	for i := range 6 {
		fetch(f, byteAt(oddAt+8*i, RSP), RAX)
		fetch(f, byteAt(digitsAt384+8*i, RSP), RCX)
		f.ADCQ(RCX, RAX)
		f.MOVQ(RAX, byteAt(oddAt+8*i, RSP))
	}
	f.MOVQ(I32(1), byteAt(oddAt+48, RSP))
	clear32(f, RAX, RCX)
	x := logic(g, xor, g.load(byteAt(oddAt, RSP), anyLanes), g.constant(words(special384, 0)), g.constant(words(special384, 0)))
	x = logic(g, xorOr, g.load(byteAt(oddAt+16, RSP), anyLanes), g.constant(words(special384, 2)), x)
	for _, from := range [][4]int64{{1, 0, 3, 2}, {2, 3, 0, 1}} {
		x = logic(g, or, x, g.pick(x, from), x)
	}
	x = logic(g, or, x, g.op("VPSUBQ", nothing, allLanes, nil, g.zero(), x, unknown), x)
	g.store(g.op("VPSRAQ", 63, allLanes, nil, nil, x, unknown), byteAt(specialAt, RSP)) // zero for special384
	g.emit(f, &masks)
}

// turned384 says whether column c takes the opposite of its entries. Two levels of sums and four doublings keep the sign,
// and each addition of the chain changes it.
func turned384(c int) bool { return c%2 == 0 || c == 23 }

// splitDigits writes for each part and four columns the rows (|d| − 1)/2, and masks for the entries that are negated. A
// digit is negative if its top bit is clear. For even k all signs change.
func splitDigits(f *file) {
	const xnorAnd, xor3 = 0x82, 0x96
	g, masks := newGraph(), maskSet{}
	for v := range 6 {
		var turn [4]int64
		for l := range turn {
			turn[l] = int64(oneIf(turned384(4*v+l))) - 1
		}
		for j := range 4 {
			x := g.op("VPSRLVQ", nothing, allLanes, nil, g.spread(byteAt(oddAt+12*j+2*v, RSP), anyLanes[0]), g.constant([4]int64{1, 5, 9, 13}), unknown)
			top := g.op("VPSRAQ", 63, allLanes, nil, nil, g.op("VPSLLQ", 60, allLanes, nil, nil, x, unknown), unknown)
			g.store(logic(g, xnorAnd, x, top, g.constant(all(7))), byteAt(digitsAt384+256*v+64*j, RSP))
			g.store(logic(g, xor3, top, g.constant(turn), g.spread(byteAt(evenAt, RSP), anyLanes[0])), byteAt(digitsAt384+256*v+64*j+32, RSP))
		}
	}
	g.emit(f, &masks)
}

// planeUnit is twiceUnit with its products in place.
func planeUnit(f *file) {
	p, g, masks := ifma384, newGraph(), maskSet{lane2, byteMask, lane0 | lane1 | lane2, lane0 | lane1, lane0 | lane2 | lane3, lane1 | lane2 | lane3, lane1}
	const s, t, H, G, u = 0, 2, 3, 1, 2
	f.begin("times384plane", "Copies the state at R9 to DI, which moves on, and doubles it CX times.")
	for k := range 8 {
		f.VMOVDQU(byteAt(32*k, R9), y(k))
		f.VMOVDQU(y(k), byteAt(32*k, RDI))
	}
	f.ADDQ(I32(256), RDI)
	f.TESTL(ECX, ECX)
	f.JEQ(f.to("done"))
	one := func(v, lane, k int, r ranges) *value { return g.spread(byteAt(256*v+32*k+8*lane, R9), r[lane]) }
	state := func(lane, k int) *value {
		return one(0, lane, k, p.twice.state(k))
	}
	a := p.each(func(k int) *value {
		x := g.subIn(lane0|lane1|lane2, state(t, k), state(H, k), state(s, k))
		return g.subIn(lane0|lane1, x, x, state(t, k))
	})
	round1, round2 := p.twice.first, p.twice.second
	round1.quick, round2.quick = true, true
	c := times384(g, a, p.raisedIn(g, lane0|lane2|lane3, p.each(func(k int) *value { return state(s, k) }), a), round1)
	for _, k := range p.order {
		g.store(c[k], byteAt(256+32*k, R9))
	}
	a = p.each(func(k int) *value {
		first := func(lane int) *value {
			return one(1, lane, k, c[k].ranges)
		}
		return g.subIn(lane1|lane2|lane3, first(G), first(G), first(u))
	})
	b := p.each(func(k int) *value {
		return g.blend(lane2, g.blend(lane1, c[k], g.load(byteAt(32*k, R9), p.twice.state(k))), a[k])
	})
	c = times384(g, a, b, round2)
	within(c, p.twice.state)
	for _, k := range p.order {
		g.store(c[k], byteAt(32*k, R9))
	}
	var table []uint64
	for _, x := range g.seeds {
		table = append(table, uint64(x[0]), uint64(x[1]), uint64(x[2]), uint64(x[3]))
	}
	for k, mask := range masks {
		if mask != byteMask {
			loadMask(f, k, mask)
		}
	}
	f.LEAQ(wideWords(table), RAX)
	f.onLine("loop")
	f.note("asks for the code and the constants that follow")
	for line := range 4 {
		f.PREFETCHT1(byteAt(64*line, R10))
	}
	f.PREFETCHT1(ptr(R8))
	f.ADDQ(I32(256), R10)
	f.ADDQ(imm8(64), R8)
	pause(f, 0)
	g.byCycles(33)
	f.timed(f.unit, []int{}, func() { g.emit(f, &masks) })
	f.DECL(ECX)
	f.JNE(f.to("loop"))
	f.label("done")
	f.RET()
}

// turnStep writes four vectors of limbs at a time turned, to places behind DI.
func (m *program) turnStep(place int, in []sum, write func(g *rows, limb func(i, k int) *value)) *waiting {
	s := &laneStep{laneField: m.laneField, kind: "turn"}
	for _, x := range in {
		s.in = append(s.in, x[0].waiting)
	}
	s.own = func(_ *file, g *graph) {
		write(&rows{graph: g}, func(i, k int) *value {
			within(element{s.operand(g, i)[k]}, m.allFresh)
			return s.operand(g, i)[k]
		})
	}
	out := s.gives(fresh384)[0].waiting
	out.place = place
	return out
}

// A part has 1,024 bytes of table: for x and then y, the eight entries of each limb.
func (m *program) tables384(x, y [8]sum) (t [2][]*waiting) {
	for c, entries := range [][8]sum{x, y} {
		for h := range 2 {
			t[c] = append(t[c], m.turnStep(tablesAt384+512*c+32*h, entries[4*h:4*h+4], func(g *rows, limb func(i, k int) *value) {
				for k := range 8 {
					for j, v := range g.turn([4]*value{limb(0, k), limb(1, k), limb(2, k), limb(3, k)}) {
						g.store(v, byteAt(1024*j+64*k, RDI))
					}
				}
			}))
		}
	}
	return t
}

// look384 reads coordinate c in the tables of two parts at CX, whole, and picks by the rows at R8. y is negated under K1
// and K3. The difference goes to DI and the sum to BX.
func (m *program) look384(tables []*waiting, c, v, h int) (difference, total sum) {
	s, two := &laneStep{laneField: m.laneField, kind: "look", in: tables, forms: []int{v, h}}, near384(2)
	s.point = func(f *file) {
		f.LEAQ(byteAt(tablesAt384+2048*h+512*c, RSP), RCX)
		f.LEAQ(byteAt(digitsAt384+256*v+128*h, RSP), R8)
	}
	s.own = func(f *file, g *graph) {
		for j := range 2 * c {
			f.VMOVDQU(byteAt(64*j+32, R8), Y0)
			f.VPMOVQ2M(Y0, kreg(1+2*j))
		}
		for k := range 8 {
			var e [2]*value
			p := g.constant(all(two[k]))
			for j := range e {
				four := func(i int) *value { return g.load(byteAt(1024*j+64*k+32*i, RCX), m.allFresh(k)) }
				e[j] = g.op("VPERMT2Q", nothing, allLanes, four(0), g.load(byteAt(64*j, R8), same(0, 7)), four(1), func(_, b span) span { return b }) // as four(0)
				if c == 1 {
					e[j] = g.negatedIn(upperRows[j], p, e[j])
				}
			}
			for i, x := range []*value{g.add(g.sub(p, e[0]), e[1]), g.add(e[0], e[1])} {
				within(element{x}, func(int) ranges { return s.out[i].ranges(k) })
				g.store(x, byteAt(32*k, laneResults[i]))
			}
		}
	}
	most := func(k int) span { return span{0, 2 * two[k]} }
	return s.gives(most), s.gives(most)
}

// lanes384Times is the program between the plane and the chain. It returns the steps that write the columns, Z and Z².
func lanes384Times() (m *program, states []*waiting, columns []*waiting, Z, u *waiting) {
	m = &program{laneField: lanes384, slotsAt: slotsAt384, fence: 3, paced: true}
	var a [3]plane384
	for i := range a {
		for l, x := range []*sum{&a[i].s, &a[i].eta, &a[i].t, &a[i].H} {
			*x = m.given(tablesAt384+256*(4*i+l), func(k int) span { return ifma384.twice.state(k)[l] })
			states = append(states, (*x)[0].waiting)
		}
	}
	x, y, half := m.odd384(a)
	tables := m.tables384(x, y)
	out, z := m.columns384(half, func(v, h int) (p twoPoints) {
		p.h, p.x = m.look384(tables[0], 0, v, h)
		p.rise, p.n = m.look384(tables[1], 1, v, h)
		return p
	})
	for v, p := range out { // as rows, the top column first
		columns = append(columns, m.turnStep(columnsAt384+512*(5-v), []sum{p.x, p.n}, func(g *rows, limb func(i, k int) *value) {
			for q := range 4 {
				for l, x := range g.turn([4]*value{limb(q/2, q%2), limb(q/2, q%2+2), limb(q/2, q%2+4), limb(q/2, q%2+6)}) {
					g.store(x, byteAt(128*(3-l)+32*q, RDI))
				}
			}
		}))
	}
	return m, states, columns, z[0].waiting, m.sqr(z)[0].waiting
}

func init() { lanes384.routines = append(lanes384.routines, times384Routine) }

func times384Routine(f *file) {
	noStepFails384(special384)
	body := x86File()
	body.forIFMA, body.unit = f.forIFMA, "fastp384_times"
	g, masks := line384{&rows{graph: newGraph()}}, maskSet{ownMask, byteMask, lane0, lane0 | lane1, lane1 | lane2}

	body.note("(x, 2y, z, 2y) in limbs")
	entry := &program{laneField: lanes384, slotsAt: slotsAt384}
	limbs := entry.given(columnsAt384, func(int) span { return span{0, 2<<48 - 2} })
	for k := range 8 {
		word := func(c int) *value { return g.graph.spread(byteAt(48*c+min(6*k, 40), RDX), anyLanes[0]) }
		x := g.blend(lane0, g.blend(lane2, word(1), word(2)), word(0))
		if k < 7 {
			x = g.low(x, 48)
		} else {
			x = g.op("VPSRLQ", 16, allLanes, nil, nil, x, func(_, _ span) span { return span{0, 1<<48 - 1} })
		}
		x = g.shlEach(x, [4]int64{0, 1, 0, 1})
		within(element{x}, func(int) ranges { return limbs[0].ranges(k) })
		g.store(x, byteAt(columnsAt384+32*k, RSP))
	}
	loadMask(body, 0, lane0)
	loadMask(body, 2, lane2)
	g.emit(body, &maskSet{lane0, byteMask, lane2})
	splitScalar(body)
	body.LEAQ(codeAt(unitAt("times384plane")), R10)
	first := entry.intoPlane(limbs)[0].waiting
	first.readBy = never
	texts := len(entry.texts)
	frame := entry.run(body, entry.order(first))
	early := []LabelRef{unitAt(entry.label(texts)), unitAt(entry.label(len(entry.texts)))}
	body.LEAQ(byteAt(digitsAt384, RSP), R9)
	state := ifma384.twice.enter(g.graph, entry.each(func(k int) *value { return g.load(first.address().Offset(32*k), first.ranges(k)) }), [4]int{0, 1, 2, 3})
	within(state, ifma384.twice.state)
	for k, x := range state {
		g.store(x, byteAt(32*k, R9))
	}
	g.emit(body, &masks)
	body.note("the states of 2P[j], 4P[j] and 8P[j]")
	body.LEAQ(byteAt(columnsAt384, RSP), RDI)
	body.label("planes")
	body.LEAQ(codeAt(body.to("planes")), R10)
	body.LEAQ(NewDataAddr(NewStaticSymbol("Lwide"), entry.wideFrom), R8)
	for _, n := range []int{1, 1, 94, 1, 1, 94, 1, 1, 94, 1, 1, 0} {
		body.MOVL(imm32(n), ECX)
		body.CALL(unitAt("times384plane"))
	}
	m, states, columns, Z, u := lanes384Times()
	for i := range 24 {
		var limb [4]*value
		for j := range limb {
			limb[j] = g.load(byteAt(columnsAt384+768*j+32*i, RSP), ifma384.twice.state(i%8))
		}
		for l, x := range g.turn(limb) {
			if w := states[i/8*4+l]; i/8 != 1 || l != 1 {
				within(element{x}, func(int) ranges { return w.ranges(i % 8) })
				g.store(x, w.address().Offset(32*(i%8)))
			} else {
				g.values = slices.DeleteFunc(g.values, func(y *value) bool { return y == x }) // eta of 4P is not read
			}
		}
	}
	g.emit(body, &masks)
	splitDigits(body)
	steps := paths(m.order(append(columns, u)...))
	Z.readBy, u.readBy = never, never
	body.LEAQ(codeAt(unitAt(m.label(0))), R10)
	clear32(body, RBP)
	body.remark("no fences in the products")
	frame = max(frame, m.run(body, steps))
	for _, w := range states {
		require(w.readBy < slices.IndexFunc(steps, func(s *laneStep) bool { return s.kind == "turn" }), "a table takes the place of a state")
	}

	m.enter(f, "fastp384_times", frame, "TIMES on P-384: SI points to the scalar, DX to the point, DI to the result.")
	ahead(f, "calls", f.PREFETCHT1, "Lfastp384_times", f.to("planes"))
	ahead(f, "texts", f.PREFETCHT1, early[0], early[1])
	f.line("%s", strings.TrimSuffix(body.String(), "\n"))
	f.label("chain")
	f.note("the state of the top column, on y² = x³ − 3Z⁴·x + b′: Z = 1, f1 = x − Z², f2 = 3(x + Z²) and f3 = 0")
	for k, mask := range masks[2:] {
		loadMask(f, 2+k, mask)
	}
	f.KMOVW(K0, EBP)
	f.ANDL(imm8(layout("PACED")), EBP)
	f.LEAQ(byteAt(digitsAt384, RSP), R9)
	f.LEAQ(byteAt(columnsAt384, RSP), R10)
	var uu halfRows
	for i := range uu {
		limb := func(k int) *value { return g.load(u.address().Offset(32*k), u.ranges(k)) }
		uu[i] = g.turnOne([4]*value{limb(i), limb(i + 2), limb(i + 4), limb(i + 6)}, 0)
	}
	x := g.get(R10, 0, fresh384(0))
	N, f1 := g.sum(g.get(R10, 1, fresh384(0))), g.sum(g.less(x, uu))
	three := g.and(x, uu)
	g.put(lineX, g.sum(x))
	g.put(lineN, N)
	g.put(lineZ, g.sum(g.number(func(k int) int64 { return int64(oneIf(k == 0)) })))
	g.put(lineF2, g.sum(g.and(three, g.twice(three))))
	g.put(lineF3, halfRows{g.zero(), g.zero()})
	g.hand(N, f1, g.moved(f1))
	g.emit(f, &masks)
	f.MOVL(I32(22), ECX)
	f.MOVL(I32(4), EBX)
	f.CALL(unitAt("times384double"))
	f.label("column")
	f.CALL(unitAt("times384add"))
	f.MOVL(I32(4), EBX)
	f.CALL(unitAt("times384double"))
	f.DECL(ECX)
	f.JNE(f.to("column"))
	f.note("16A is doubled in a copy, for special384, and added to the last column; Y0 to Y5 wait where columns have been")
	const twin = 64 * lineRows
	for i := range 16 {
		if i < 10 {
			f.VMOVDQU(byteAt(32*i, R9), Y6)
			f.VMOVDQU(Y6, byteAt(twin+32*i, R9))
		} else {
			f.VMOVDQU(y(i-10), byteAt(columnsAt384+32*i, RSP))
		}
	}
	f.CALL(unitAt("times384add"))
	for i := range 6 {
		f.VMOVDQU(byteAt(columnsAt384+32*(10+i), RSP), y(i))
	}
	f.ADDQ(imm32(twin), R9)
	f.MOVL(I32(1), EBX)
	f.CALL(unitAt("times384double"))
	chosen := func(i int) (r halfRows) {
		const choice = 0xca
		for h := range r {
			mask, a, b := g.graph.spread(byteAt(specialAt, RSP), anyLanes[0]), g.get(R9, i-lineRows, lineSpan(i))[h], g.get(R9, i, lineSpan(i))[h]
			r[h] = argued(logic(g.graph, choice, mask, a, b), func(l int) span { return hull(a.ranges[l], b.ranges[l]) }) // all ones or zero
		}
		return r
	}
	f.note("(X/Z², N/(2Z³)) is (4X, 4N, 2Z), with Z times the scale of the columns")
	z := chosen(lineZ)
	z = g.sum(halfRows{}, term384{z, g.moved(z), func(j int) *value { return g.graph.spread(Z.address().Offset(32*j), Z.limbs[j]) }})
	x, N = chosen(lineX), chosen(lineN)
	packed384(g.rows, m.each(func(k int) *value {
		return g.shlEach(g.turnOne([4]*value{x[k%2], N[k%2], z[k%2], z[k%2]}, int64(k/2)), [4]int64{2, 2, 1, 1})
	}))
	g.emit(f, &masks)
	m.leave(f)

	planeUnit(f)
	held := []int{0, 1, 2, 3, 4, 5}
	f.begin("times384double", "Doubles the state at R9 BX times, each time with a change of sign.")
	f.onLine("loop")
	pause(f, 0)
	f.timed(f.unit, held, func() {
		g.double()
		g.byCycles(42)
		g.emit(f, &masks)
	})
	f.DECL(EBX)
	f.JNE(f.to("loop"))
	f.RET()
	f.begin("times384add", "Takes the state S to −(S + T), for the next column T, 128 bytes behind R10.")
	f.SUBQ(I32(-128), R10)
	f.note("the point, by whole vectors, since the address steps (x86.go)")
	for i := range 4 {
		f.VMOVDQU(byteAt(32*i, R10), Y6)
		f.VMOVDQU(Y6, byteAt(64*linePoint+32*i, R9))
	}
	pause(f, 0)
	f.timed(f.unit, held, func() {
		g.addition(fresh384(0))
		g.byCycles(38)
		g.emit(f, &masks)
	})
	f.RET()
}
