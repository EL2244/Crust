package main

import (
	"fmt"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The points of the 52 windows of [k]P come from a program on four lanes, in the limbs of gen/avx2521.go. A quad is four
// elements, and most bounds each in units; 0 marks a lane that holds nothing. A factor of a product has one unit.
type quad struct {
	most, held [4]int64 // held bounds the empty lanes too, which products take along
	at         int
	born, last int
}

// A tally is a sum of lanes of quads with signs, and a four has a tally for each lane, or none.
type laneOf struct {
	of    *quad
	lane  int
	minus bool
}
type tally []laneOf
type four = sideBySide[tally]

func (q *quad) lane(l int) tally {
	require(q.most[l] > 0, "an empty lane")
	return tally{{q, l, false}}
}
func (q *quad) lanes() (x four) {
	for l := range x {
		if q.most[l] > 0 {
			x[l] = q.lane(l)
		}
	}
	return x
}
func (t tally) and(u ...tally) tally { return slices.Concat(append([]tally{t}, u...)...) }
func (t tally) by(c int) (u tally) {
	for range max(c, -c) {
		for _, s := range t {
			u = append(u, laneOf{s.of, s.lane, s.minus != (c < 0)})
		}
	}
	return u
}
func (t tally) less(u ...tally) tally { return t.and(tally(slices.Concat(u...)).by(-1)) }
func (t tally) every() four           { return four{t, t, t, t} }
func (t tally) most() (n int64) {
	for _, s := range t {
		n += s.of.most[s.lane]
	}
	return n
}
func mostOf(x four) (n [4]int64) {
	for l := range x {
		n[l] = x[l].most()
	}
	return n
}

// plainOf returns the quad that x is, if it can be a factor as it stands.
func plainOf(x four) *quad {
	q := x[slices.IndexFunc(x[:], func(t tally) bool { return t != nil })][0].of
	for l, t := range x {
		if t != nil && !slices.Equal(t, tally{{q, l, false}}) || q.most[l] > 1 {
			return nil
		}
	}
	return q
}

// A deed is a step of the program: mul, sqr, hold (sums, carried or not), pack, pick or entries.
type deed struct {
	kind    string
	in      []four
	out     []*quad
	carried bool
	picks   [][]int // pick: for each pair of results the tables, from 1, with their signs
	n       int     // the table, the group of eight windows or the row of four
}

type laneProgram struct {
	deeds  []*deed
	point  *quad    // X, Y, Z
	tables [4]int64 // their ranges
	shapes []string
	texts  []func(*laneLoop)
}

func (m *laneProgram) do(d *deed, most ...[4]int64) []*quad {
	for _, x := range d.in {
		for _, s := range slices.Concat(x[:]...) {
			s.of.last = len(m.deeds)
		}
	}
	for _, n := range most {
		if d.carried { // cut521v adds 2^28 to a limb of 32 bits with a sign; carries, below 16, stay within a unit
			require((slices.Max(n[:])+1)*unit521 < 1<<31, "a sum is too large to carry")
			n = [4]int64{min(n[0], 1), min(n[1], 1), min(n[2], 1), min(n[3], 1)}
		}
		d.out = append(d.out, &quad{most: n, born: len(m.deeds), last: len(m.deeds)})
	}
	m.deeds = append(m.deeds, d)
	return d.out
}

func (m *laneProgram) mul(a, b four) four {
	return m.do(&deed{kind: "mul", in: []four{a, b}, carried: true}, maxOf(mostOf(a), mostOf(b)))[0].lanes()
}
func (m *laneProgram) sqr(a four) four {
	return m.do(&deed{kind: "sqr", in: []four{a}, carried: true}, mostOf(a))[0].lanes()
}
func (m *laneProgram) hold(a four) four {
	return m.do(&deed{kind: "hold", in: []four{a}}, mostOf(a))[0].lanes()
}
func (m *laneProgram) carry(a four) four {
	return m.do(&deed{kind: "hold", in: []four{a}, carried: true}, mostOf(a))[0].lanes()
}

// lines reads formulas (quads.go). With "mul" in front, squares in all lanes are made as products.
func (m *laneProgram) lines() fourLanes[tally] {
	return fourLanes[tally]{
		mul: func(a, b four, square bool, word string) four {
			if require(word == "" || word == "mul", "no such word: "+word); square && word == "" {
				return m.sqr(a)
			}
			return m.mul(a, b)
		},
		store: func(a four, carried bool, word string) four {
			if require(carried == (word == "") && (carried || word == "held"), "no such word: "+word); carried {
				return m.carry(a)
			}
			return m.hold(a)
		}}
}

type tallies = map[string]tally
type fours = map[string]four

// maxOf leaves a lane empty unless both factors have it.
func maxOf(a, b [4]int64) (n [4]int64) {
	for l := range n {
		n[l] = max(a[l], b[l]) * int64(oneIf(a[l] > 0 && b[l] > 0))
	}
	return n
}

// At the scale F a point is (x·F², y·F³). A twoPower is −2^j·P or 2^j·P with n = 2y, by the doubling in tangent coordinates
// (chapter 2), which takes Q to −2Q and the scale F to nF. (b, gg) is the point before at the new scale.
type twoPower struct{ x, n, D, b, gg tally }

// doublings returns the points for j up to 9, and the ratios n₀n₁n₂, n₃n₄, n₅n₆n₇ and n₅n₆n₇n₈ of their scales.
func (m *laneProgram) doublings() (p [10]twoPower, ratio [9]tally) {
	v := tallies{"x": m.point.lane(0), "y": m.point.lane(1), "z": m.point.lane(2)}
	const first = `
		n ~ 2*y
		mul: zz, g = z*z, n*n
		l, b, gg = (x - zz)*(x + zz), g*x, g*g
		L = 3*l
		LL = L*L
		ratio ~ n`
	const goOn, anew = "g, DD, Ln, ratio = n*n, D*D, L*n, ratio*n", "g, DD, Ln = n*n, D*D, L*n; ratio ~ n"
	const tangent = `
		L ~ Ln + DD
		b, LL, gg = g*x, L*L, g*g`
	const double = `
		D ~ LL - 3*b
		ld = (2*L)*D
		n, D, L, kept = ld + gg, D, L, ratio
		x ~ D + b`
	for j := range 9 {
		switch j {
		case 0:
			m.lines().elements(first, v)
		case 3, 5:
			m.lines().elements(anew+tangent, v)
		default:
			m.lines().elements(goOn+tangent, v)
		}
		p[j].x, p[j].n, p[j].b, p[j].gg, ratio[j] = v["x"], v["n"], v["b"], v["gg"], v["ratio"]
		m.lines().elements(double, v)
		p[j+1].D, v["ratio"] = v["D"], v["kept"]
	}
	p[9].x, p[9].n = v["x"], v["n"]
	return p, ratio
}

// common returns, for D the product of the four lanes of c: D, D², D³, in each lane the product of the other three, and
// the products a and b of two pairs, which take the idle lanes.
func (m *laneProgram) common(c, a0, a1, b0, b1 four) (d tally, d2, d3, others, a, b four) {
	v := tallies{}
	for name, x := range map[string]four{"c": c, "A": a0, "a": a1, "B": b0, "b": b1} {
		for l := range x {
			v[fmt.Sprint(name, l)] = x[l]
		}
	}
	m.lines().elements(`
		c01, p1, c23, p3 = c0*c1, A1*a1, c2*c3, A3*a3
		p0, D, p2, q3 = A0*a0, c01*c23, A2*a2, B3*b3
		o0, o1, o2, o3 = c1*c23, c0*c23, c3*c01, c2*c01
		s0, s1, s2, s3 = D*D, D*D, D*D, D*D
		q0, q1, q2, cube = B0*b0, B1*b1, B2*b2, D*s3`, v)
	return v["D"], lanesOf(v, "s0 s1 s2 s3"), v["cube"].every(), lanesOf(v, "o0 o1 o2 o3"), lanesOf(v, "p0 p1 p2 p3"), lanesOf(v, "q0 q1 q2 q3")
}

// lanesOf sets four named elements side by side.
func lanesOf(v tallies, names string) (x four) {
	for l, name := range strings.Fields(names) {
		x[l] = valueIn(v)("", name)
	}
	return x
}

// oddIn has the odd multiples in the quads of a table.
var oddIn = [4][4]int{{1, 3, 5, 7}, {17, 19, 21, 23}, {15, 13, 11, 9}, {31, 29, 27, 25}}

// A seed is a point with y, not 2y, in each lane.
type seed struct{ x, y four }

// seeds returns 1, 3, 5 and 7 times P and −Q for Q = 32P, the points 16P, −Q, −16Q and −24Q in the lanes of centre, and
// two factors of their common scale. p[j] is (−2)^j·P, so p[5], p[7] and p[9] are 1, 4 and 16 times −Q.
//
// 3 = 4 − 1, 5 = 4 + 1 and 7 = 8 − 1 of both, and 24 = 16 + 8 of −Q; below, points go by their multiple of ±P. With Zj the
// scale of p[j], the points 1, 4 and 8 are at Z3, 16 is at Z5 = n34·Z3, 32, 128 and 256 are at Z8 = rQ·Z5, and 256 and 512
// at Z9 = n8·Z8 = w4·Z5. The denominators are h4, h8, h128, h256, whose product is H, and D9. All go to the scale
// 2·Z9·D9·H = 2·tj·Zj, so
//
//	t9 = D9·H,  t8 = n8·t9,  t5 = w4·t9,  t3 = n34·t5.
//
// A slope is a difference of m = 2y times lj = t/hj; M256 is −m256 at Z9. Ratios and t go by j, points by their multiple.
// Names join the factors of a product: nD = n8·D9, nwD = n34·w4·D9.
func (m *laneProgram) seeds() (small [2]seed, centre seed, twoT3, rP tally) {
	p, ratio := m.doublings()
	v := tallies{"rP": ratio[2], "n34": ratio[4], "rQ": ratio[7], "w4": ratio[8], "n8": p[8].n, "D9": p[9].D,
		"x1": p[0].x, "m1": p[0].n, "x4": p[2].b, "m4": p[2].gg, "x8": p[3].x, "m8": p[3].n.by(-1), "x16": p[4].b, "m16": p[4].gg,
		"x32": p[5].x, "m32": p[5].n, "x128": p[7].b, "m128": p[7].gg, "x256": p[8].x, "m256": p[8].n.by(-1), "M256": p[8].gg,
		"x512": p[9].x, "m512": p[9].n}
	m.lines().elements(`
		nD, wD, rP2, rQ2 = D9*n8, D9*w4, rP*rP, rQ*rQ
		x32, x1, m1, m32 = x32*rQ2, x1*rP2, m1*rP2, m32*rQ2
		h256, h8, h128, h4 = x256 - x32, x8 - x1, x128 - x32, x4 - x1
		hQ, hP, m1, m32 = h256*h128, h8*h4, rP*m1, rQ*m32
		h256nD, H, h128nD, nwD = h256*nD, hQ*hP, h128*nD, n34*wD
		l256, h8nwD, l128, h4nwD = hP*h128nD, h8*nwD, hP*h256nD, h4*nwD
		l8, l4, t5, t8 = h4nwD*hQ, h8nwD*hQ, H*wD, H*nD`, v)
	// The slopes for 3, 5 and 7, and in the idle lanes t3 and t9.
	m.lines().elements(`
		t3, u3, u5, u7 = nwD*H, (m4 + m1)*l4, (m4 - m1)*l4, (m1 + m8)*l8
		t9, u96, u160, u224 = D9*H, (m128 + m32)*l128, (m128 - m32)*l128, (m32 + m256)*l256`, v)
	// To the common scale: x takes (2t)², and y = m/2 takes (2t)³.
	m.lines().elements(`
		q3, q9, q5, q8 = (2*t3)*(2*t3), (2*t9)*(2*t9), (2*t5)*(2*t5), (2*t8)*(2*t8)
		m1, qm512, m16, m32 = q3*m1, q9*m512, q5*m16, q8*m32
		X1, X512, X16, X32 = q3*x1, q9*x512, q5*x16, q8*x32
		X256, X8, X128, X4 = q8*x256, q3*x8, q8*x128, q3*x4
		Y1, Y512, Y16, Y32 = m1*t3, qm512*t9, m16*t5, m32*t8`, v)
	// x = u² − x₁ − x₂ and y = u·(x₁ − x) − y₁, where the first point is −1, 1 and −1. The idle lane finds the slope for 768.
	m.lines().elements(`
		idle, s3, s5, s7 = t3*t3, u3*u3, u5*u5, u7*u7
		x1, x3, x5, x7 = X1, s3 - X4 - X1, s5 - X4 - X1, s7 - X8 - X1
		u768, s3, s5, s7 = (m512 + M256)*H, (X1 - x3)*u3, (X1 - x5)*u5, (X1 - x7)*u7
		y3, y5, y7 ~ s3 + Y1, s5 - Y1, s7 + Y1
		held: u768, u96, u160, u224 ~ u768, u96, u160, u224
		s768, s96, s160, s224 = u768*u768, u96*u96, u160*u160, u224*u224
		x768, x96, x160, x224 = s768 - X256 - X512, s96 - X128 - X32, s160 - X128 - X32, s224 - X256 - X32
		s768, s96, s160, s224 = (X512 - x768)*u768, (X32 - x96)*u96, (X32 - x160)*u160, (X32 - x224)*u224
		y768, y96, y160, y224 ~ s768 - Y512, s96 + Y32, s160 - Y32, s224 + Y32`, v)
	small = [2]seed{{lanesOf(v, "x1 x3 x5 x7"), lanesOf(v, "Y1 y3 y5 y7")}, {lanesOf(v, "X32 x96 x160 x224"), lanesOf(v, "Y32 y96 y160 y224")}}
	return small, seed{lanesOf(v, "X16 X32 X512 x768"), lanesOf(v, "Y16 Y32 Y512 y768")}, v["t3"].by(2), v["rP"]
}

// odd returns x and y of the odd multiples of P and of Q at one scale, and the factors of that scale. All additions are
// affine, and their denominators go into the scale. With j = 1, 3, 5, 7 in the lanes it makes 16 ± j and 32 − j of P, and
// 16 ± j and 24 + j of −Q.
func (m *laneProgram) odd() (x, y [2][4]four, scale [3]tally) {
	small, centre, twoT3, rP := m.seeds()
	var h [4]four // from each centre
	for _, i := range []int{0, 2, 1, 3} {
		h[i] = m.carry(centre.x[i].every().less(small[i/2].x))
	}
	hP, hQ := m.mul(h[0], h[1]), m.mul(h[2], h[3])
	yP, yQ := m.carry(small[0].y), m.carry(small[1].y)
	Y16, Y32, Y512, Y768 := centre.y[0].every(), centre.y[1].every(), centre.y[2].every(), centre.y[3].every()
	// A slope has the product of all other denominators: of its lane, and of the others. Y32 is of −32P.
	d, d2, d3, others, w1, w3 := m.common(m.mul(hP, hQ), yP.less(Y32), h[0], Y768.less(yQ), h[2])
	butP, butQ := m.mul(others, hQ), m.mul(others, hP)
	but0, but2 := m.mul(h[1], butP), m.mul(h[3], butQ)
	slope := []four{m.mul(but0, Y16.less(yP)), m.mul(but0, Y16.and(yP)), m.mul(w1, butP),
		m.mul(but2, Y512.less(yQ)), m.mul(but2, Y512.and(yQ)), m.mul(w3, butQ)}
	xOfCentre := m.mul(d2, centre.x)
	for i, yj := range []four{yP, yQ} {
		x[i][0], y[i][0] = m.mul(d2, small[i].x), m.mul(d3, yj)
		for k := range 3 {
			v := fours{"u": slope[3*i+k], "xj": x[i][0], "xc": xOfCentre[2*i+k/2].every(), "yj": y[i][0]}
			if k != 0 && k != 2*i { // j is subtracted
				v["yj"] = y[i][0].by(-1)
			}
			m.lines().quads("x = u*u - xj - xc; y ~ u*(xj - x) - yj", v)
			x[i][1+k], y[i][1+k] = v["x"], v["y"]
		}
	}
	for k := range y[1] {
		y[1][k] = y[1][k].by(-1)
	}
	x[1][3], y[1][3] = x[1][3].from(3, 2, 1, 0), y[1][3].from(3, 2, 1, 0) // as oddIn has them
	return x, y, [3]tally{twoT3, d, rP}
}

const xOfP, xOfQ, yOfP, yOfQ = 1, 2, 3, 4

func (m *laneProgram) pack(table int, x [4]four) {
	m.tables[table-1] = 0
	for _, q := range x {
		most := mostOf(q)
		m.tables[table-1] = max(m.tables[table-1], slices.Max(most[:]))
	}
	m.do(&deed{kind: "pack", in: x[:], n: table})
}

// pick looks up eight windows. It returns two rows for each sum of tables.
func (m *laneProgram) pick(group int, carried bool, picks ...[]int) (rows []four) {
	var most [][4]int64
	for _, list := range picks {
		n := int64(0)
		for _, t := range list {
			n += m.tables[max(t, -t)-1]
		}
		most = append(most, all(n), all(n))
	}
	for _, q := range m.do(&deed{kind: "pick", n: group, carried: carried, picks: picks}, most...) {
		rows = append(rows, q.lanes())
	}
	return rows
}

const rows521v = 13

// windows521v adds aQ and bP for the digits 32a + b of the windows, over one denominator. Row 13 has −P and the scale.
func windows521v() *laneProgram {
	m := &laneProgram{point: &quad{most: [4]int64{1, 1, 1, 0}, held: all(1), at: quadsOf}}
	x, y, scale := m.odd()
	for t, table := range [][4]four{x[0], x[1], y[0], y[1]} {
		m.pack(1+t, table)
	}
	var h, dy, before, slope [rows521v + 1]four // before[r] is the product of h up to r
	for r := range rows521v {
		if r%2 == 0 {
			copy(h[r:], m.pick(r/2, true, []int{xOfQ, -xOfP}))
		}
		if before[r] = h[r]; r > 0 {
			before[r] = m.mul(h[r], before[r-1])
		}
	}
	rise := func(r int) four {
		if dy[r][0] == nil {
			copy(dy[r&^1:], m.pick(r/2, true, []int{yOfQ, -yOfP}))
		}
		return dy[r]
	}
	d, d2, d3, after, w1, w2 := m.common(before[rows521v-1], rise(1), before[0], rise(2), before[1])
	for r := rows521v - 1; r >= 0; r-- { // after is the product of h from r + 1 on, and of the other lanes
		if r > 2 {
			slope[r] = m.mul(rise(r), m.mul(after, before[r-1]))
		} else {
			slope[r] = m.mul([]four{rise(0), w1, w2}[r], after)
		}
		if r > 0 {
			after = m.mul(h[r], after)
		}
	}
	for k := range 4 {
		x[0][k], x[1][k], y[0][k] = m.mul(d2, x[0][k]), m.mul(d2, x[1][k]), m.mul(d3, y[0][k])
	}
	for t, table := range [][4]four{x[0], x[1], y[0]} {
		m.pack(1+t, table)
	}
	entries := func(r int, x, less, y, lessY four) { // x − less and 2(y − lessY)
		m.do(&deed{kind: "entries", in: []four{x, less, y, lessY}, n: r})
	}
	v := tallies{"a": scale[0], "b": scale[1], "c": scale[2], "z": m.point.lane(2), "d": d}
	m.lines().elements("ab, cz = a*b, c*z; F = ab*cz; F = F*d", v)
	none := m.carry(d.less(d).every())
	entries(rows521v, m.hold(four{x[0][0][0], v["F"]}), none, none, y[0][0])
	var xs, ys []four
	for r := range rows521v {
		if r%2 == 0 {
			xs, ys = m.pick(r/2, false, []int{xOfQ, xOfP}, []int{xOfP}), m.pick(r/2, false, []int{yOfP})
		}
		s := m.sqr(slope[r])
		entries(r, s, xs[r%2], m.mul(slope[r], xs[2+r%2].and(xs[r%2]).less(s)), ys[r%2])
	}
	return m
}

// The frame behind R12: a factor and the columns of products, another factor, digits, tables, quads and entries. R14 is
// set so that the products of gen/avx2521.go find their scratch, and planes lie side by side.
const quadBytes, entryBytes = 32 * planes521, 160
const factorAt = 32 * 27
const placesAt = factorAt + quadBytes
const tablesOf = placesAt + 128*(rows521v+1)/2
const quadsOf = tablesOf + 4*4*quadBytes

func tableAt(t int) int { return tablesOf + 4*quadBytes*(t-1) }

// Loops over planes are units, so that deeds of one shape share the text. A loop finds what differs in registers: places
// lists the places behind R12 to which they point.
type laneLoop struct {
	*file
	places []int
}

var pointers521 = []Register{RAX, RCX, RBX, RSI, RDX, RDI, R8, R9, R10, R11, R13, R15}

func (f *laneLoop) at(place int) Mem {
	if place < placesAt { // the factors
		return byteAt(place, R12)
	} else if !slices.Contains(f.places, place) {
		f.places = append(f.places, place)
	}
	return byteAt(0, pointers521[slices.Index(f.places, place)])
}

// plane is the plane that a loop has reached: BP counts up to zero.
func (f *laneLoop) plane(place int) Mem { return f.at(place).Offset(quadBytes).Idx(RBP, 1) }

// loop calls the unit with this text.
func (m *laneProgram) loop(f *file, text func(*laneLoop)) {
	trial := &laneLoop{file: x86File()}
	text(trial)
	if !slices.Contains(m.shapes, trial.String()) {
		m.shapes, m.texts = append(m.shapes, trial.String()), append(m.texts, text)
	}
	for i, place := range trial.places {
		f.LEAQ(byteAt(place, R12), pointers521[i])
	}
	f.CALL(unitAt(fmt.Sprint("avx2lanes521loop", slices.Index(m.shapes, trial.String()))))
}

func (m *laneProgram) writeLoops(f *file) {
	for i, text := range m.texts {
		f.begin(fmt.Sprint("avx2lanes521loop", i), "A loop over planes; see loop.")
		text(&laneLoop{file: f})
		f.RET()
	}
}

func (f *laneLoop) overPlanes(body func()) {
	f.MOVQ(imm32(-quadBytes), RBP)
	f.label("plane")
	body()
	f.ADDQ(imm8(32), RBP)
	f.JNE(f.to("plane"))
}

// sum521v puts a plane of x together in r: terms from one quad with one sign share a load. A lane begins
// with a move, or with a difference from zero. It returns the bounds of all lanes.
func sum521v(f *laneLoop, x four, r, t VecPhysical) (held [4]int64) {
	used, begun := 0, 0
	for l := range x {
		x[l] = slices.Clone(x[l])
		slices.SortStableFunc(x[l], func(a, b laneOf) int { return oneIf(a.minus) - oneIf(b.minus) })
		used |= oneIf(x[l] != nil) << l
	}
	for {
		next := slices.IndexFunc(x[:], func(t tally) bool { return len(t) > 0 })
		if next < 0 {
			return held
		}
		head, begins := x[next][0], !has(begun, next)
		lanes, order, inPlace, alike := 0, 0, true, true
		for l := range x {
			i := slices.IndexFunc(x[l], func(s laneOf) bool { return s.of == head.of && s.minus == head.minus })
			if i < 0 || has(begun, l) == begins || begins && i > 0 && head.minus {
				continue
			}
			lanes, order = lanes|1<<l, order|x[l][i].lane<<(2*l)
			inPlace, alike = inPlace && x[l][i].lane == l, alike && x[l][i].lane == head.lane
			x[l] = slices.Delete(x[l], i, i+1)
		}
		from, to, moves := Op(f.plane(head.of.at)), t, begins && !head.minus
		if begun == 0 || lanes == used {
			to = r
		}
		if load := map[bool]VecPhysical{true: to, false: t}[moves]; !inPlace || moves {
			switch {
			case inPlace:
				f.VMOVDQU(from, load)
			case alike:
				order = 0x55 * head.lane
				f.VPBROADCASTQ(from.(Mem).Offset(8*head.lane), load)
			default:
				f.VPERMQ(imm8(order), from, load)
			}
			from = load
		}
		if inPlace {
			order = 0xe4
		}
		switch {
		case moves:
		case begins:
			f.VPSUBD(from, noLimbs, to)
		case head.minus:
			f.VPSUBD(from, r, to)
		default:
			f.VPADDD(from, r, to)
		}
		if to != r {
			f.VPBLENDD(imm8(lanes&1*3|lanes&2*6|lanes&4*12|lanes&8*24), to, r, r)
		}
		for l := range held {
			if has(lanes, l) || to == r {
				held[l] = held[l]*int64(oneIf(!begins)) + head.of.held[order>>(2*l)&3]
			}
		}
		begun |= lanes
	}
}

var noLimbs = Y12

// zeroFor clears noLimbs if a lane of the sums has no term to add.
func (f *laneLoop) zeroFor(sums []four) {
	for _, x := range sums {
		for _, t := range x {
			if t != nil && !slices.ContainsFunc(t, func(s laneOf) bool { return !s.minus }) {
				f.VPXOR(X12, X12, X12)
				return
			}
		}
	}
}

// pass writes sums to their places, and carries those that are to be factors.
func pass521v(f *laneLoop, x []four, to []int, carried []bool) (held [4]int64) {
	f.zeroFor(x)
	if slices.Contains(carried, true) {
		constants521v(f.file)
	}
	for k := range x {
		if carried[k] {
			f.VPXOR(xmm(3+k), xmm(3+k), xmm(3+k))
		}
	}
	f.overPlanes(func() {
		for k := range x {
			held = sum521v(f, x[k], y(k), y(5+k))
			if carried[k] {
				require((slices.Max(held[:])+1)*unit521 < 1<<31, "an empty lane is too large to carry")
				held = all(1)
				cut521v(f.file, y(k), y(3+k), y(5+k))
				f.VMOVDQU(y(5+k), y(3+k))
			}
			require(to[k] >= quadsOf || slices.Max(held[:]) <= 1, "an empty lane is too large for a factor")
			f.VMOVDQU(y(k), f.plane(to[k]))
		}
	})
	for k := range x {
		if carried[k] {
			round521v(f.file, y(3+k))
			f.VPADDD(f.at(to[k]), y(3+k), Y0)
			f.VMOVDQU(Y0, f.at(to[k]))
		}
	}
	return held
}

// A table has for each plane the low limbs of its 16 entries in two vectors, then the high limbs. placeOf521 is the place
// of lane l of quad i in its vector, with the choice of the vector in the top bit.
func placeOf521(i, l int) uint64 { return uint64(l/2*4 + i%2*2 + l%2 + i/2<<7) }

func (d *deed) pack(f *laneLoop) {
	f.zeroFor(d.in)
	f.overPlanes(func() {
		for i, x := range d.in {
			sum521v(f, x, y(i), y(4+i))
		}
		for k := range 4 {
			f.VSHUFPS(imm8([]int{0x88, 0xdd}[k/2]), y(k%2*2+1), y(k%2*2), y(8+k%2))
			f.VMOVDQU(y(8+k%2), f.at(tableAt(d.n)).Offset(4*quadBytes+32*k).Idx(RBP, 4))
		}
	})
}

// pick reads all entries. A group has the places and signs for Q, then those for P. Words 0, 1, 4 and 5 of a vector
// belong to the first row. The time of vpermd, vblendvps and vpsignd is taken not to depend on places and signs (chapter 13).
func (d *deed) pick(f *laneLoop) {
	place, sign := map[int]Op{xOfQ: Y8, yOfQ: Y8, xOfP: Y9, yOfP: Y9}, map[int]Op{yOfQ: Y10, yOfP: Y11}
	for i := range 4 {
		f.VMOVDQU(f.at(placesAt+128*d.n).Offset(32*i), []Op{Y8, Y10, Y9, Y11}[i])
	}
	if d.carried {
		constants521v(f.file)
		f.VPXOR(X6, X6, X6)
		f.VPXOR(X7, X7, X7)
	}
	f.overPlanes(func() {
		found := map[[2]int]Op{}
		for k, list := range d.picks {
			var limbs [2]Op
			for half := range limbs {
				for _, signed := range list {
					t := max(signed, -signed)
					r := found[[2]int{t, half}]
					if r == nil {
						r = y(len(found))
						at := byteAt(tableAt(t)+4*quadBytes+64*half, R12).Idx(RBP, 4)
						f.VPERMD(at, place[t], r)
						f.VPERMD(at.Offset(32), place[t], Y12)
						f.VBLENDVPS(place[t], Y12, r, r)
						if found[[2]int{t, half}] = r; sign[t] != nil {
							f.VPSIGND(sign[t], r, r)
						}
					}
					if limbs[half] == nil {
						limbs[half] = r
					} else if signed < 0 {
						f.VPSUBD(r, limbs[half], limbs[half])
					} else {
						f.VPADDD(r, limbs[half], limbs[half])
					}
				}
				if d.carried {
					cut521v(f.file, limbs[half], y(6+half), Y12)
					f.VMOVDQU(Y12, y(6+half))
				}
			}
			f.VPUNPCKLDQ(limbs[1], limbs[0], Y4)
			f.VMOVDQU(Y4, f.plane(d.out[2*k].at))
			f.VPUNPCKHDQ(limbs[1], limbs[0], Y5)
			f.VMOVDQU(Y5, f.plane(d.out[2*k+1].at))
		}
	})
	if d.carried {
		f.note("limb 8 carries into limb 9, and limb 17 twice into limb 0")
		f.VPADDD(Y7, Y7, Y7)
		for k, unpack := range []func(...Op){f.VPUNPCKLDQ, f.VPUNPCKHDQ} {
			unpack(Y6, Y7, Y0)
			f.VPADDD(f.at(d.out[k].at), Y0, Y0)
			f.VMOVDQU(Y0, f.at(d.out[k].at))
		}
	}
}

// place gives the quads their places, and returns that of the entries and the end of both. A place is free from the deed
// behind the last that reads it. Quads that live beside entries come first, so that entries can lie over the others.
func (m *laneProgram) place() (entries, end int) {
	placed, from := []*quad{m.point}, slices.IndexFunc(m.deeds, func(d *deed) bool { return d.kind == "entries" })
	for _, late := range []bool{true, false} {
		entries = end
		for _, d := range m.deeds {
			for _, q := range d.out {
				if (q.last >= from) != late {
					continue
				}
				for q.at = quadsOf; slices.ContainsFunc(placed, func(p *quad) bool { return p.at == q.at && p.born <= q.last && q.born <= p.last }); {
					q.at += quadBytes
				}
				placed, end = append(placed, q), max(end, q.at+quadBytes)
			}
		}
	}
	return entries, max(end, entries+4*(rows521v+1)*entryBytes)
}

// run writes the program.
func (m *laneProgram) run(f *file, entriesAt int) {
	for _, d := range m.deeds {
		wide := func(x four) bool { n := mostOf(x); return slices.Max(n[:]) > 1 }
		switch d.kind {
		case "hold":
			m.loop(f, func(f *laneLoop) { d.out[0].held = pass521v(f, d.in, []int{d.out[0].at}, []bool{d.carried}) })
		case "pack":
			m.loop(f, d.pack)
		case "pick":
			m.loop(f, d.pick)
			for _, q := range d.out {
				q.held = q.most
			}
		case "entries":
			for k := range 2 {
				a, b := d.in[2*k][0][0].of, d.in[2*k+1][0][0].of
				require(fmt.Sprint(d.in[2*k:2*k+2]) == fmt.Sprint([]four{a.lanes(), b.lanes()}), "entries take whole quads")
				require((slices.Max(a.held[:])+slices.Max(b.held[:]))<<k <= entryUnits, "an entry is too large")
				f.LEAQ(byteAt(a.at, R12), RSI)
				f.LEAQ(byteAt(b.at, R12), RDX)
				f.LEAQ(byteAt(entriesAt+4*entryBytes*d.n+entryBytes/2*k, R12), RDI)
				f.CALL(unitAt(fmt.Sprint("avx2lanes521words", k)))
			}
		default:
			var sums []four
			var to []int
			var carried []bool
			at := []int{factorAt, 0}
			for k, x := range d.in {
				if q := plainOf(x); q != nil {
					require(slices.Max(q.held[:]) <= 1, "an empty lane is too large for a factor")
					at[k] = q.at
				} else {
					sums, to, carried = append(sums, x), append(to, at[k]), append(carried, wide(x))
				}
			}
			if sums != nil {
				m.loop(f, func(f *laneLoop) { pass521v(f, sums, to, carried) })
			}
			for k := range d.in {
				f.LEAQ(byteAt(at[k], R12), []Op{RSI, RDX}[k])
			}
			d.out[0].held = all(1)
			f.LEAQ(byteAt(d.out[0].at, R12), RDI)
			f.CALL(unitAt("avx2lanes521" + d.kind))
		}
	}
}

// An entry has the words of x, then those of 2y, each from limbs of up to four units plus those of 6p.
const entryUnits = 4

// windowUnits writes what the program calls, and returns the range of the words of entries.
func windowUnits(f *file, c *chain521) box {
	defer func(was int, b func(int) spot) { stride, planeOfB = was, b }(stride, planeOfB)
	stride, planeOfB = 4, func(j int) spot { return spot{plane(RDX, j), fmt.Sprintf("b[%d] b[%d]", j, j+planes521)} }
	store := func() {
		for j := range planes521 {
			f.VMOVDQU(y(j), plane(RDI, j))
		}
		f.RET()
	}
	v := avx2521
	v.follow(v.loose, v.loose, 1, func(f *file) { thirds521v(f, squares521v, true); columns521v(f) })
	v.follow(v.loose, v.loose, 32, func(f *file) { thirds521v(f, six521v, false); columns521v(f) })
	f.begin("avx2lanes521sqr", "The squares of the quad at SI to DI.")
	f.timed("avx2lanes521square", []int{}, func() { thirds521v(f, squares521v, true) })
	f.JMP(unitAt("avx2lanes521mul_carries"))
	f.begin("avx2lanes521mul", "The products of the quads at SI and DX to DI.")
	f.timed("avx2lanes521product", []int{}, func() { thirds521v(f, six521v, false) })
	f.label("carries")
	f.timed("avx2lanes521columns", registersFrom(0, planes521), func() { columns521v(f) })
	store()

	entryWords(f, c, 0)
	return entryWords(f, c, 1)
}

func entryWords(f *file, c *chain521, up int) box {
	f.begin(fmt.Sprint("avx2lanes521words", up), fmt.Sprintf("%d times the quad at SI less that at DX, lane by lane as words to DI, %d bytes apart.", 1<<up, entryBytes))
	c.open()
	var limb [18]*datum
	var w [9]*datum
	var most box
	none := c.zero()
	for j := range planes521 {
		bias := int64(3 * (mask29 - oneIf(j == 0)))
		both := c.loose("VPSUBD", plane(RDX, j), c.loose("VMOVDQU", plane(RSI, j)))
		if up == 1 {
			both = c.doubled(both)
		}
		both = c.loose("VPADDD", fourTimes(uint64(3*mask29<<32|bias)), both)
		between(bias-entryUnits*unit521, 3*mask29+entryUnits*unit521).within(between(0, 1<<32-1))
		r := alike4(0, 3*mask29+entryUnits*unit521)
		limb[j], limb[j+9] = c.do("VPBLENDD", r, imm8(0xaa), none, both), c.do("VPSRLQ", r, imm8(32), both)
		for i := range w {
			if w[i] == nil && limb[2*i] != nil && limb[2*i+1] != nil {
				w[i] = c.add(c.up(limb[2*i+1], 29), limb[2*i])
				most[i] = w[i].r[0]
			}
		}
	}
	for odd := range 2 {
		for h, name := range strings.Fields("VPUNPCKLQDQ VPUNPCKHQDQ") {
			a, b := c.loose(name, w[2+odd], w[odd]), c.loose(name, w[6+odd], w[4+odd])
			c.put(c.loose("VINSERTI128", imm8(1), low{b}, a), byteAt(entryBytes*h+32*odd, RDI))
			c.put(c.loose("VPERM2I128", imm8(0x31), b, a), byteAt(entryBytes*(2+h)+32*odd, RDI))
		}
	}
	for l := range 4 {
		c.store("VMOVQ", low{c.loose("VPERMQ", imm8(l), w[8])}, byteAt(entryBytes*l+64, RDI))
	}
	c.ret()
	return most
}

func squares521v(f *file, i, j int) { sixSquared521v(f, i, j, nil) }
