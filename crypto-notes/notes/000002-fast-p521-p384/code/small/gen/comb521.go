package main

import (
	"crypto/elliptic"
)

// [k]G on P-521 by a comb in four lanes (chapter 5). With H = G/2 and m = 2k − n, [k]G = [m]H, and m = Σ ±2^i over
// i < 523, the signs being the bits of k + (2^523 − 1 − n)/2. Column c of lane l has the places 12v + 3l + c, v < 42, in
// seven sets of six teeth, whose tables serve all lanes and columns; the places from 504 on are an eighth set of column 2.
// So [k]G = Σ 8^l·(4A[l][2] + 2A[l][1] + A[l][0]), where A[l][c] is a sum of seven or eight entries, the leaves.
//
// No step fails for 0 < k < n, to which the handler holds (routines.go). A sum of two points fails if they are equal or
// opposite, and 2R + S if S is R or −2R. Each point carries the places of its signs, and each step checks that no choice of
// signs makes such a sum or difference a multiple of n (signs.go). In proofs/NistP/Routines/Ifma521, Comb.lean says the
// same, and Base0.correct and Base1.correct (with fences) are about the text.
var shape521 = &combShape{laneField: lanes521, curve: elliptic.P521(), sets: 8, leaves: 22, signs: 523, scale: 1,
	set: func(leaf int) int { set, _ := leafAt(leaf); return set }, teeth: teeth, turned: turned,
	twin:  func(leaf int) int { return []int{nothing, leaf + 8}[oneIf(leaf < 7)] },
	below: func(leaf, lane int) int { _, column := leafAt(leaf); return 3*lane + column },
	// The complement of y is p − y.
	negate: func(g *graph, y *value, k, j int) *value {
		const xorAnd = 0x28
		return g.op("VPTERNLOGQ", xorAnd, allLanes, y, g.load(byteAt(0, laneOperands[2+j]), anyLanes), g.constant(all(1<<width521(k)-1)),
			func(_, ones span) span { return span{0, ones.hi} })
	}}

// A leaf is of column 2 up to 7, of column 1 up to 14, and else of column 0.
func leafAt(leaf int) (set, column int) {
	if leaf < 8 {
		return leaf, 2
	}
	return (leaf - 1) % 7, 1 - (leaf-8)/7
}

// teeth lists the places of a leaf in a lane, and first is the row at which their entries begin.
func teeth(leaf, lane int) (places []int, first int) {
	set, column := leafAt(leaf)
	switch {
	case set < 7:
		for i := range 6 {
			places = append(places, 12*(6*set+i)+3*lane+column)
		}
	case lane == 0:
		return []int{513, 516, 519, 522}, 16
	default:
		for _, p := range []int{504, 505, 506, 514, 515} {
			places = append(places, p+3*lane-3)
		}
	}
	return places, 0
}

// turned says whether a leaf takes the opposite of its entry. Each of three levels of sums changes the sign, and the last
// leaves of columns 1 and 0 pass the first. The join wants −A in the lanes 3 and 1, since three doublings change the sign.
func turned(leaf, lane int) bool { return (lane%2 == 0) != (leaf == 14 || leaf == 21) }

// twicePlus is 2R + S (catalogue, twice-plus-frame-lift), for R = (x, n) and S = (xs, ns), at the scale times E·l, and f·E.
// h4 is 4h², and e2, t2 and j2 are twice the e, t and j of the catalogue. Without l, it takes the product of the other
// lanes' f·E, so that all lanes reach one scale, and returns that.
func (m *program) twicePlus(R, S pointPair, f, l sum) (pointPair, sum) {
	of := R.of.up(1).and(S.of)
	R.of.and(S.of).neverZero(m.group)
	of.neverZero(m.group)
	v := m.lines(`
		h ~ xs - x; r ~ ns - n
		h4 = (2*h)*(2*h)
		w = (xs + 2*x)*h4
		E = r*r - w
		scale = E*f`, map[string]sum{"x": R.x, "n": R.n, "xs": S.x, "ns": S.n, "f": f, "l": l})
	if l == nil {
		v["l"], v["scale"] = m.others(v["scale"])
	}
	m.lines(`
		E = E*l; n = n*l
		e2 = h*(2*n)
		t2 = e2*h4; rE = r*E; EE = E*E
		j2 ~ 2*rE + t2
		u = n*(rE + t2)
		X = xs*EE + e2*j2
		EEE = EE*E
		N = j2*(2*u + EE) + (-ns)*EEE`, v)
	return pointPair{v["X"], v["N"], of}, v["scale"]
}

// lanesComb521 adds up 4A[2] + 2A[1] + A[0] in each lane, at the scale 8F.
func lanesComb521() (m *program, x, n, F *waiting) {
	m = &program{laneField: lanes521, slotsAt: shape521.slotsAt(), fence: 16, // the places bear on speed alone
		asks: map[int]string{0: lanes521.label(early521), 38: "fastp521_comb_join", 64: "ifma521double", 85: "ifma521add"}}
	leaf := shape521.entries(m)
	column := func(p []pointPair) ([]pointPair, sum) { // down to two points, and the scale of their sum
		p, f := m.level(p, true)
		p, g := m.level(p, false)
		return p, m.mul(xApart(p), m.mul(g, f))
	}
	a, fa := column(leaf[:8])
	b, fb := column(leaf[8:15])
	c, fc := column(leaf[15:])
	d, z := m.twicePlus(m.alone(a, fb), m.alone(b, fa), m.mul(fa, fb), fc)
	d, f := m.twicePlus(d, m.alone(c, z), m.mul(fc, z), nil)
	d.of.joins(apart521, m.group)
	return m, m.hold(d.x, carriedSum), m.hold(d.n, carriedSum), f[0].waiting // in the ranges of the join
}

// early521 counts the texts that are asked for at the start.
const early521 = 10
