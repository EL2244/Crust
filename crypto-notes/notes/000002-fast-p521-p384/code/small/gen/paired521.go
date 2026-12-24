package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]P on P-521 by paired windows (chapter 4). Of k and k − n one is odd, call it m. Then m = Σ ±2^i over i < 521, the
// signs being the bits from 1 on of m + 2^521. The lowest place is t, five places make an odd digit below 32 in size, and
// two digits a window e = 32a + b: m = t + 2·Σ e[w]·1024^w over w < 52. Tables have the odd multiples of P and of −32P. The
// points e[w]·P come four at a time, all at one scale, so that they are affine on one curve. The chain of rows521.go
// then starts at the top window. Its steps take S to −2S or to −2S + T, so ten of them give 1024S + T for each of the other
// windows. With T = −e[w]·P that ends in S = −(m − t)/2·P, and a last −2S + t·P is m·P.
//
// No step fails for 0 < k < n and P on the curve. Take points as the integers that multiply P, whose order n is prime. A
// sum fails if its operands are equal or opposite, a doubling if its operand is zero. For the tables and windows, operands
// and their sums and differences are not zero and below 2^11 in size. For the chain noStepFails521 goes through all signs.
// The theorem is NistP.Routines.Ifma521.times_sound.
const windowRows = 13

// noStepFails521 checks S and 1024S ± e, and then the last step, which adds t to m − t.
func noStepFails521(n *big.Int) {
	places := make([]int, 40*windowRows)
	for i := range places {
		if places[i] = i; i%10 == 9 {
			signs{places[:i+1]}.neverZero(n)
		}
	}
	signs{{0}, {0}, {0}, places[:len(places)-2]}.joins(1, n) // three places below the others, one at a time
}

// writes gives a step its text, and results with the ranges that the text finds.
func (s *laneStep) writes(text func(f *file, g *graph) []element) (out []sum) {
	s.own = func(f *file, g *graph) {
		for i, e := range text(f, g) {
			for _, k := range s.order {
				g.store(e[k], byteAt(32*k, laneResults[i]))
			}
		}
	}
	f := x86File()
	f.forIFMA = true
	for _, e := range text(f, newGraph()) {
		out = append(out, s.gives(func(k int) span { return natural(widest(e[k].ranges)) }))
	}
	return out
}

func hull(a, b span) span { return span{min(a.lo, b.lo), max(a.hi, b.hi)} }

// The frame, in bytes: nine words for m + 2^521, in three vectors; for each row of windows a vector of digits b and one
// of digits a; the rows of the chain; two tables; the points; the slots. X, N and M of the first doublings lie
// where the tables will.
const (
	digits2At   = 3 * 32
	chainAt     = digits2At + 64*(windowRows+1)
	earlyAt     = chainAt + joinBytes
	oddTablesAt = earlyAt
	pointsAt    = oddTablesAt + 16*slotBytes
	moreAt      = pointsAt + 2*(windowRows+1)*slotBytes

	earlyBytes, rowBytes, slotBytes = 3 * rowBytes, 96, 11 * 32
	earlyX, earlyN, earlyM          = 0, 1, 2
)

// gathered turns row i behind the doublings j into lanes.
func (m *program) gathered(i int, j ...int) sum {
	s := &laneStep{laneField: lanes521, kind: fmt.Sprint("across ", i, j)}
	s.point = func(f *file) {
		for l := range j {
			f.LEAQ(byteAt(earlyAt+earlyBytes*j[l]+rowBytes*i, RSP), laneOperands[l])
		}
	}
	return s.writes(func(_ *file, g *graph) []element {
		e := make(element, 11)
		for v := range 3 {
			var in [4]*value
			for l := range in {
				in[l] = g.load(byteAt(32*v, laneOperands[l]), stateRanges([]int{earlyX: rowX, earlyN: rowN, earlyM: rowN}[i], v))
			}
			for l := range min(4, 11-4*v) {
				e[10-4*v-l] = (&rows{graph: g}).turnOne(in, int64(l))
			}
		}
		return []element{e}
	})[0]
}

// cofactors has for each h the product of all others, over the four lanes too, and q is the product of all.
func (m *program) cofactors(h []sum) (l []sum, q sum) {
	up := m.tree(h)
	two, others := m.across(up[len(up)-1][0])
	q = m.mul(two, two.from(2, 3, 0, 1))
	return m.outside(up, others), q
}

// A round adds points at a scale F, whose x differ by h. The sums come out at 2qF.
type round521 struct {
	*program
	l         []sum
	q, q2, q3 sum
}

func (m *program) round(h []sum) (r round521) {
	for i := range h {
		h[i] = m.single(h[i], i%2)
	}
	r.program = m
	r.l, r.q = m.cofactors(h)
	r.q2 = second(m.sqr(r.q.by(2)))
	r.q3 = second(m.mul(r.q, r.q2))
	return r
}

// second raises a product that serves as a second factor throughout.
func second(a sum) sum {
	lanes521.raise(a[0].waiting)
	a[0].open = false
	return a
}

// single makes one element of a sum.
func (m *program) single(a sum, form int) sum {
	if a.bare() {
		return a
	}
	x := m.hold(a, form)
	x.stairs = form == secondFactor
	return sum{{x, 1, inOrder, allLanes}}
}

// point4 is a pair of which no signs are followed.
func point4(x, n sum) pointPair { return pointPair{x: x, n: n} }

// moved is p at the new scale.
func (r round521) moved(p pointPair) pointPair { return r.scaled(p, r.q2, r.q3) }

// plus is a + b for the difference rise of their n at the old scale, with a and the x of b at the new one.
func (r round521) plus(i int, rise sum, a pointPair, x sum) pointPair {
	v := r.lines("s = s*l; X = s*s - xa - xb; N = 2*(xa - X)*s - na",
		map[string]sum{"s": rise, "l": r.l[i], "xa": a.x, "na": a.n, "xb": x})
	return point4(v["X"], v["N"])
}

// keep gives an element its place in the frame.
func keep(a sum, at int) sum {
	a[0].place, a[0].open = at, false
	require(!a[0].raised, "a raised element in a table")
	return a
}

// but negates some lanes.
func but(a sum, lanes int) sum { return a.only(allLanes - lanes).less(a.only(lanes)) }

// tables521 makes the odd multiples below 32 of B = P and of B = −32P, in the order 1 3 5 7, 15 13 11 9, 17 19 21 23,
// 31 29 27 25. The chain has left (−2)^j·P at the scale Z[j], and M[j] = Z[10]/Z[j]. The tables are at the scale 4f·Z[10].
func (m *program) tables521() (table [2][4]pointPair, f sum) {
	var near [2]pointPair // B, 4B, −8B and 16B
	var h []sum
	for i := range near {
		j := []int{5 * i, 5*i + 2, 5*i + 3, 5*i + 4}
		M := m.gathered(earlyM, j...)
		M2 := m.sqr(M)
		near[i] = point4(m.mul(m.gathered(earlyX, j...), M2), m.mul(m.gathered(earlyN, j...), m.mul(M, M2)))
		h = append(h, near[i].x.from(1, 1, 1, 2).less(near[i].x.lane(0)))
	}
	ends := func(a, b sum, i int) sum {
		return m.single(a.lane(3).only(lane0).and(b.from(0, 0, 3, 3).only(lane1|lane2)).and(m.gathered(i, 10, 10, 10, 10).only(lane3)), firstFactor)
	}
	far := point4(ends(near[0].x, near[1].x, earlyX), ends(near[0].n, near[1].n, earlyN)) // 16B and −32B, for both

	// 3B = −B + 4B, 5B = B + 4B and 7B = −B + 8B in the lanes 1 to 3. Lane 0 repeats lane 1, and B takes its place.
	a, low := m.round(h), [2]pointPair{}
	far, h = a.moved(far), nil
	for i, p := range near {
		rise := but(p.n.from(1, 1, 1, 2), lane3).and(but(p.n.lane(0), lane2))
		p = a.moved(p)
		signed := point4(p.x.lane(0), but(p.n.lane(0), lane2).by(-1))
		s := a.plus(i, rise, signed, p.x.from(1, 1, 1, 2))
		first := func(b, s sum) sum { return m.single(b.only(lane0).and(s.only(allLanes-lane0)), firstFactor) }
		low[i] = point4(first(p.x, s.x), first(p.n, s.n))
		h = append(h, far.x.lane(int64(2*i)).less(low[i].x), far.x.lane(int64(2*i+1)).less(low[i].x))
	}

	// −J + 16B, J + 16B and −J + 32B for J = B, 3B, 5B, 7B.
	b := m.round(h)
	farX := m.mul(far.x, b.q2)
	for i, J := range low {
		n16, n32, x16, x32 := far.n.lane(int64(2*i)), far.n.lane(int64(2*i+1)), farX.lane(int64(2*i)), farX.lane(int64(2*i+1))
		K := b.moved(J)
		less := point4(K.x, K.n.by(-1))
		table[i] = [4]pointPair{K, b.plus(2*i, n16.and(J.n), less, x16), b.plus(2*i, n16.less(J.n), K, x16),
			b.plus(2*i+1, J.n.less(n32), less, x32)}
		for r, p := range table[i] {
			keep(p.x, oddTablesAt+slotBytes*(8*i+r))
			keep(p.n, oddTablesAt+slotBytes*(8*i+4+r))
		}
	}
	return table, m.mul(a.q, b.q)
}

// Masks of a look-up, from K2 on: for each digit the lanes with an entry below eight, the others, and those with bit 63.
var lookMasks = maskSet{secret(1), secret(2), secret(3), secret(4), secret(5), secret(6)}

// entries reads part 0 (x) or 1 (n) of both tables in full, and gives the difference and the sum of the entries for a
// row of windows. A digit has the place of its entry in the low four bits. Bit 63 says for b that the signs of the entries
// differ, which exchanges difference and sum, and for a that both are negated.
func (m *program) entries(table [2][4]pointPair, part, row, form int) (difference, total sum) {
	s := &laneStep{laneField: lanes521, kind: fmt.Sprint("entries ", part, row), more: lookMasks}
	most := func(k int) (r span) {
		for _, x := range s.after {
			r = hull(r, x.limbs[k])
		}
		return r
	}
	for _, p := range slices.Concat(table[0][:], table[1][:]) {
		s.after = append(s.after, []sum{p.x, p.n}[part][0].waiting)
	}
	s.point = func(f *file) {
		f.LEAQ(byteAt(oddTablesAt+4*slotBytes*part, RSP), RSI)
		f.LEAQ(byteAt(digits2At+64*row, RSP), RDX)
	}
	out := s.writes(func(f *file, g *graph) []element {
		var digit [2]*value
		eight := wideWords([]uint64{8, 8, 8, 8})
		for i := range digit {
			f.VMOVDQU(byteAt(32*i, RDX), y(14+i))
			f.VPTESTNMQ(eight, y(14+i), kreg(2+3*i))
			f.VPTESTMQ(eight, y(14+i), kreg(3+3*i))
			if digit[i] = g.arrives(14+i, anyLanes); part == 1 {
				f.VPMOVQ2M(y(14+i), kreg(4+3*i))
			}
		}
		zero := ifma521.bias(func(k int) int64 { return most(k).hi })
		if form == secondFactor {
			zero = stairs521(func(k int) span { return minus(most(k), most(k)) })
		}
		d, t := make(element, 11), make(element, 11)
		for _, k := range ifma521.order {
			var e [2]*value
			for i := range e {
				e[i] = digit[i]
				for half := range 2 {
					four := func(r int) *value {
						return g.load(byteAt(slotBytes*(8*i+2*half+r)+32*k, RSI), same(most(k).lo, most(k).hi))
					}
					// The masks of the halves are complements, so no lane keeps the digit, and the range holds in the end.
					e[i] = g.op("VPERMI2Q", nothing, lookMasks[3*i+half], e[i], four(0), four(1), func(a, _ span) span { return a })
				}
			}
			d[k], t[k] = g.sub(g.add(e[1], g.seed(all(zero[k]))), e[0]), g.add(e[0], e[1])
			if part == 1 { // both lie around 2p, and so do their opposites
				times := func(n int64) *value { return g.constant(all(multiple521(n)[k])) }
				t[k] = g.add(t[k], times(1))
				swap := func(a, b *value) *value {
					return g.op("VMOVDQA64", nothing, lookMasks[2], a, nil, b, hull)
				}
				turn := func(a *value) *value {
					return g.op("VPSUBQ", nothing, lookMasks[5], a, times(4), a, func(a, b span) span { return hull(minus(a, b), b) })
				}
				d[k], t[k] = turn(swap(d[k], t[k])), turn(swap(t[k], d[k]))
			}
		}
		return []element{d, t}
	})
	out[0][0].stairs = form == secondFactor
	return out[0], out[1]
}

// paired521 makes −e[w]·P for w = 4r + l in lane l of row r, and t·P in lane 0 behind them, at the scale 8f·Z[10].
func paired521() (m *program, points []pointPair, f sum) {
	m = &program{laneField: lanes521, slotsAt: moreAt, runs: 2, // the places bear on speed alone
		asks: map[int]string{0: "fastp521_windows_chain", 24: "ifma521add"}}
	table, f := m.tables521()
	var h, xs []sum
	for r := range windowRows {
		d, t := m.entries(table, 0, r, r%2)
		h, xs = append(h, d), append(xs, keep(t, pointsAt+slotBytes*2*r))
		if r^1 < windowRows { // it is done with when the neighbour has its l
			keep(d, pointsAt+slotBytes*(2*(r^1)+1))
		}
	}
	c := m.round(h)
	for r := range windowRows {
		rise, ns := m.entries(table, 1, r, firstFactor)
		points = append(points, m.chordOf(xs[r], rise, ns, c.l[r], c.q2, c.q3))
	}
	rise, ns := m.entries(table, 1, windowRows, firstFactor) // for b = t, sum less difference is 2n of t·P
	points = append(points, point4(m.mul(table[0][0].x, c.q2), m.mul(m.single(ns.less(rise), carriedSum), c.q3)))
	for r, p := range points {
		keep(p.x, pointsAt+slotBytes*2*r)
		keep(p.n, pointsAt+slotBytes*(2*r+1))
	}
	return m, points, m.mul(f, c.q)
}

// oddScalar521 writes m + 2^521: k + 2^521, less n if k is even.
func oddScalar521(f *file) {
	rest := new(big.Int).Lsh(big.NewInt(1), 521)
	rest.Sub(rest, elliptic.P521().Params().N)
	add := []GPPhysical{RBX, RCX, RDI, R8, R11}
	require(rest.BitLen() <= 64*len(add), "n is not near 2^521")
	f.VMOVQ(ptr(RSI), X0)
	f.VMOVQ(X0, R9)
	f.ANDL(imm8(1), R9L)
	f.LEAQ(byteAt(-1, R9), R10)
	f.SHLQ(imm8(9), R9)
	for i, r := range add {
		f.MOVQ(U64(new(big.Int).Rsh(rest, uint(64*i)).Uint64()), r)
		f.ANDQ(R10, r)
	}
	for i := range 9 { // ANDQ has cleared the carry
		f.VMOVQ(at(i, RSI), X0)
		f.VMOVQ(X0, RAX)
		if i < len(add) {
			f.ADCQ(add[i], RAX)
		} else if i < 8 {
			f.ADCQ(imm8(0), RAX)
		} else {
			f.ADCQ(R9, RAX)
		}
		f.MOVQ(RAX, at(i, RSP))
	}
	clear32(f, append(add, RAX, R9, R10)...)
}

// windowDigits cuts the digits. Five bits h stand for 2h − 31, which is entry h − 16, or the opposite of entry 15 − h.
// The table for a has multiples of −32P, so there the sign is the other. The last row has 15 or 16 for t.
func windowDigits(g *graph) {
	any := anyLanes[0]
	for r := range windowRows + 1 {
		var above *value
		for _, i := range []int{1, 0} {
			const xor, notXor, xorOfThree = 0x3c, 0xc3, 0x96
			var h *value
			if down := int64(2 + 5*i); r < windowRows {
				h = g.op("VPSRLVQ", nothing, allLanes, nil, g.spread(byteAt(5*r, RSP), any), g.constant([4]int64{down, down + 10, down + 20, down + 30}), unknown)
			} else {
				h = g.add(g.low(g.op("VPSRLQ", 1, allLanes, nil, nil, g.spread(ptr(RSP), any), unknown), 1), g.constant(all(15)))
			}
			up := g.sar(g.op("VPSLLQ", 59, allLanes, nil, nil, h, unknown), 63)
			place := g.low(logic(g, notXor, h, up, up), 4)
			turn := g.low(g.shr(place, 2), 1) // the rows 1 and 3 of a table run backwards
			place = logic(g, xorOfThree, place, turn, g.add(turn, turn))
			if i == 0 {
				up = logic(g, notXor, up, above, above)
			}
			above = up
			sign := g.op("VPSLLQ", 63, allLanes, nil, nil, up, unknown)
			g.store(logic(g, xor, place, sign, sign), byteAt(digits2At+64*r+32*i, RSP))
		}
	}
}

// unpack58 turns X, Y and Z at DX, nine limbs of 58 bits each, into rows.
func (g *rows) unpack58() (x, y, z limbRow) {
	var words [9]*value
	for j := range words {
		from := min(j&^3, 5)
		var in [4]*value
		for c := range in {
			in[c] = g.load(at(9*min(c, 2)+from, RDX), same(0, 1<<58-1))
		}
		words[j] = g.turnOne(in, int64(j-from))
	}
	limbs := make(element, 12)
	for i, k := range ifma521.limb {
		j, at := ifma521.at[i]/58, ifma521.at[i]%58
		if limbs[10-k] = g.shr(words[j], at); j < 8 {
			limbs[10-k] = g.low(g.add(limbs[10-k], g.shl(g.low(words[j+1], at), 58-at)), width521(k))
		}
	}
	limbs[11] = limbs[10]
	for v := range 3 {
		four := [4]*value(limbs[4*v : 4*v+4])
		x[v], y[v], z[v] = g.turnOne(four, 0), g.turnOne(four, 1), g.turnOne(four, 2)
	}
	return padded(x), padded(y), padded(z)
}

// startRows521 sets the state of the point (X/Z², N/(2Z³)) on y² = x³ + a·x + b, for c⁴ = −a·Z⁴/3.
const startRows521 = "c = c*c; c = c*c; g := N*N; V ~ X; F ~ g + 3*c; U ~ 3*X"

func (g *rows) start(X, N, Z, c limbRow) {
	c = g.carry(g.sqr(g.carry(g.sqr(c))))
	g.put(rowX, X)
	g.put(rowV, X)
	g.put(rowN, N)
	g.put(rowZ, Z)
	g.put(rowF, g.and(g.and(g.sqr(N), c), g.and(c, c)))
	g.hand(N, g.and(g.and(X, X), X))
}

func (g *rows) one() limbRow {
	return limbRow{g.constant(all(0)), g.constant(all(0)), g.constant([4]int64{0, 0, 1, 0})}
}

func init() { lanes521.routines = append(lanes521.routines, windowed) }

// inPlace521 stops the generator if a step overwrites what the chain has left in registers or in the frame.
func inPlace521(steps []*laneStep) {
	tabled := false
	for _, s := range steps {
		require(len(s.in) <= 4, "a step needs R9 or R11")
		require(!tabled || !strings.HasPrefix(s.kind, "across"), "a table has taken the place of the first doublings")
		for _, x := range s.out {
			tabled = tabled || x.place < pointsAt
		}
	}
}

// windowed writes the routine. The point comes and goes in Jacobian coordinates, in limbs of 58 bits. END clears the frame
// and the registers.
func windowed(f *file) {
	noStepFails521(lanes521.group)
	m, points, F := paired521()
	results := []*waiting{F[0].waiting}
	for _, p := range points {
		results = append(results, p.x[0].waiting, p.n[0].waiting)
	}
	F[0].readBy = never
	body := x86File()
	body.forIFMA, body.unit = f.forIFMA, "fastp521_windows"
	steps := m.order(results...)
	frame := m.run(body, steps)
	inPlace521(steps)
	m.enter(f, "fastp521_windows", frame, "TIMES on P-521: SI points to the scalar, DX to the point and DI to the result.")
	ahead(f, "calls", f.PREFETCHT1, "Lfastp521_windows", f.to("lanes"))
	ahead(f, "steps", f.PREFETCHT1, unitAt("ifma521double"), unitAt("ifma521add"))
	oddScalar521(f)
	g, masks := &rows{graph: newGraph()}, maskSet{lane1}
	windowDigits(g.graph)
	g.emit(f, &masks)
	f.LEAQ(byteAt(chainAt, RSP), R9)
	masks.set(f)
	x, y, z := g.unpack58()
	z = g.carry(z)
	g.start(g.carry(x), g.carry(g.and(y, y)), z, z)
	g.emit(f, &masks)
	fresh := func(at Mem) (r limbRow) {
		for v := range r {
			r[v] = g.load(at.Offset(32*v), stateRanges(rowN, v))
		}
		return r
	}
	row := func(i int) limbRow { return fresh(rowAt(i, 0)) }

	f.note("X and N of (−2)^j·P for j ≤ 10; meanwhile R8 asks for the texts of the steps")
	f.LEAQ(codeAt(unitAt(m.label(0))), R8)
	f.LEAQ(byteAt(earlyAt, RSP), R10)
	f.MOVL(I32(11), ECX)
	f.JMP(f.to("keep"))
	f.label("early")
	f.MOVL(I32(1), EBX)
	f.CALL(unitAt("ifma521double"))
	f.label("keep")
	require(rowN == rowX+1 && earlyN == earlyX+1 && 11*earlyBytes <= pointsAt-earlyAt, "the rows lie otherwise")
	for v := range 6 {
		f.VMOVDQU(rowAt(rowX, 4*v), Y6)
		f.VMOVDQU(Y6, byteAt(32*v, R10))
	}
	f.line("\tmovl $((L%s - L%s) / (11 * 128) + 1), %%eax", m.label(len(m.texts)), m.label(0))
	f.label("texts")
	f.PREFETCHT1(ptr(R8))
	f.PREFETCHT1(byteAt(64, R8))
	f.SUBQ(I32(-128), R8)
	f.DECL(EAX)
	f.JNE(f.to("texts"))
	f.ADDQ(imm32(earlyBytes), R10)
	f.DECL(ECX)
	f.JNE(f.to("early"))
	f.note("M[j] = N[j]·M[j + 1] from M[10] = 1 down, since a doubling multiplies Z by N")
	g.spread(rowT, g.one())
	g.emit(f, &masks)
	f.MOVL(I32(10), ECX)
	f.label("scale")
	f.SUBQ(imm32(earlyBytes), R10)
	M := g.carry(g.mul(fresh(byteAt(rowBytes*earlyN-earlyBytes, R10)), g.limbs(rowT, row(rowT)), limbRow{}, true))
	within(M[:], func(v int) ranges { return stateRanges(rowN, v) })
	for v, limbs := range M {
		g.store(limbs, byteAt(rowBytes*earlyM-earlyBytes+32*v, R10))
	}
	g.spread(rowT, M)
	g.emit(f, &masks)
	f.DECL(ECX)
	f.JNE(f.to("scale"))
	f.note("a fence behind every second product keeps Emerald Rapids at its clock")
	f.KMOVW(K0, R11L)
	f.ANDL(imm32(layout("RUNS")), R11L)
	f.label("lanes")
	f.line("%s", strings.TrimSuffix(body.String(), "\n"))

	f.label("chain")
	f.note("the scale, and the state of the top window")
	masks.set(f)
	top := points[windowRows-1]
	eighth := g.carry(g.mul(g.laneRow(F[0].address(), F[0].waiting, 0), g.limbs(rowZ, row(rowZ)), limbRow{}, true))
	scale := g.carry(g.shifted(eighth, 3))
	g.spread(rowF8, scale)
	g.start(g.laneRow(top.x[0].address(), top.x[0].waiting, 3), g.carry(g.laneRow(top.n[0].address(), top.n[0].waiting, 3)), g.one(), scale)
	g.emit(f, &masks)
	f.LEAQ(top.x[0].address().Offset(16), RSI)
	f.MOVL(I32(4*windowRows-1), ECX)
	f.label("window")
	f.CALL(f.to("point"))
	f.MOVL(I32(9), EBX)
	f.CALL(unitAt("ifma521double"))
	f.CALL(unitAt("ifma521add"))
	f.SUBQ(imm8(8), RSI)
	f.DECL(ECX)
	f.TESTL(I32(3), ECX)
	f.JNE(f.to("window"))
	f.SUBQ(imm32(2*slotBytes-32), RSI)
	f.TESTL(ECX, ECX)
	f.JNE(f.to("window"))
	f.LEAQ(points[windowRows].x[0].address(), RSI)
	f.CALL(f.to("point"))
	f.CALL(unitAt("ifma521add"))

	f.note("(X, N/2, Z) times the scale, as (4X, 4N, 2Z)")
	s := g.state()
	Z := g.mul(s[rowZ], g.limbs(rowF8, row(rowF8)), limbRow{}, true)
	g.pack(g.shifted(g.carry(s[rowX]), 2), g.shifted(s[rowN], 2), g.carry(g.and(Z, Z)))
	g.emit(f, &masks)
	m.leave(f)

	f.begin("fastp521_windows_point", "Fetches the point at SI for ifma521add, sixteen bytes at a time, since the address steps (x86.go).")
	for h := range 2 {
		for k := range 11 {
			for _, p := range points {
				r := []sum{p.x, p.n}[h][0].limbs[k]
				require(hull(r, addend521(h, k)) == addend521(h, k), "a point is out of range")
			}
			f.VMOVDQU(byteAt(slotBytes*h+32*k, RSI), X6)
			f.VMOVDQU(X6, pointAt(h, k))
		}
	}
	f.RET()
}
