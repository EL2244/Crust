package main

import (
	"crypto/elliptic"
	"slices"

	. "github.com/mmcloughlin/avo/reg"
)

// [k]G on P-384 by a comb in four lanes (chapter 5). The signs of m (look.go) are the bits of k + (2^384 − 1 − n)/2. Row r
// of lane l has the places 8v + r + 2l, v < 48, in eight sets of six teeth, whose tables serve all lanes and rows. With
// U and V the sums of the first and the last four entries of row 0, and A that of row 1, a lane has B = (A + U) + (A + V),
// and [k]G = Σ 4^l·B[l].
//
// No step fails for 0 < k < n, as signs.go checks. A sum of two points fails if they are equal or opposite. The step of the
// join fails if T = 2R, R = O or 2R = O, and gives O for T = −4R. In proofs/NistP/Routines/Ifma384, comb384.certified says
// the same, Comb.flow_correct is about the formulas and Base0.layer about the text.
var shape384 = &combShape{laneField: lanes384, curve: elliptic.P384(), sets: 8, leaves: 16, signs: 384, scale: 0,
	set:  func(leaf int) int { return leaf % 8 },
	twin: func(leaf int) int { return []int{nothing, leaf + 8}[oneIf(leaf < 8)] },
	teeth: func(leaf, lane int) (places []int, first int) {
		for i := range 6 {
			places = append(places, 8*(6*(leaf%8)+i)+leaf/8+2*lane)
		}
		return places, 0
	},
	below: func(leaf, lane int) int { return leaf/8 + 2*lane },
	// Each level of sums changes the sign, and row 1 has one more. The join wants −B, but in lane 1.
	turned: func(leaf, lane int) bool { return (lane != 1) != (leaf >= 8) },
	negate: func(g *graph, y *value, k, j int) *value {
		return g.negatedIn(lanes384.ownMasks[1+j], g.constant(all(multiple384(1)[k])), y) // y or 2p − y
	},
	pairs: true, asks: 8,
	signMasks: func(f *file) {
		for j := range 4 {
			f.VMOVDQU(byteAt(32*(j/2), laneOperands[2+j%2]), Y13)
			f.VPTESTMQ(Y13, Y13, kreg(4+j))
		}
	}}

// lanesComb384 returns (X, Y, Z) in the lanes 0 to 2.
func lanesComb384() (m *program, result *waiting) {
	m = &program{laneField: lanes384, unpaced: true, slotsAt: shape384.slotsAt()}
	leaf := shape384.entries(m)
	row1, f1 := m.level(leaf[8:], true) // four points at the scale f1
	row1, g1 := m.level(row1, false)    // two at 2·f1·g1
	row0, f0 := m.level(leaf[:8], true)
	// A takes the factors that the second level of row 0 has, and that level those of A: both reach 2·f0·g0.
	A := m.alone(row1, m.mul(f0, m.mul(xApart(row0), xApart(row0[2:]))))
	UV, g0 := m.level(row0, false, m.mul(xApart(row1), m.mul(f1, g1.by(2))))
	last, h := m.level([]pointPair{A, UV[0], A, UV[1]}, false) // at 4·f0·g0·h
	l, half := m.others(m.mul(xApart(last), m.mul(m.mul(f0, g0.by(2)), h.by(2))))
	B := m.alone(last, l)
	joins384(A.of.up(1).and(UV[0].of).and(UV[1].of)) // both A have the same signs
	return m, m.join384(B, half)
}

// joins384 checks the steps of join384. The last sum is m, which is odd and within n of zero.
func joins384(T signs) {
	R := signs{T[3]}
	for l := 2; l >= 0; l-- {
		R.neverZero(lanes384.group)
		R.up(1).and(signs{T[l]}).neverZero(lanes384.group)
		R = R.up(2).and(signs{T[l]})
	}
	slices.Sort(R[0])
	for i := range 384 {
		require(len(R[0]) == 384 && R[0][i] == i, "the places do not tile")
	}
}

// early384 counts the texts that are asked for at the start.
const early384 = 2

// quadAdd384 takes R to −(4R + T), by quad-add-7r4 of the catalogue, for a point T = (x, n) at the scale f. R is
// (X/z, N/(2e)) at that scale, with z = Z², e = Z³ and C = cz for c = f². Here zw and zc are the old and the new z, and
// by is c. The last step takes in the scale: zw is C, so that z gets the factor f², and C becomes e·f³/2. Factors that a
// round has made serve later rounds (lanelines.go). quadAddEnd384 is the seventh round, which reads the new z or e.
const quadAdd384 = `
	l, g, q, xz = (X - C)*(X + C), N*N, N*e, x*z
	L ~ 3*l
	LL, b, gq, U = L*L, (-X)*g, q*g, xz*g
	first: L ~ L
	M ~ 2*b + LL; D ~ M + b; h ~ M - U
	LD, gg, hh, gqn = L*D, g*g, h*h, gq*n
	first: h ~ h
	H ~ 2*LD + gg; s ~ H + gqn; I ~ 4*hh
	ss, w, v, IU = s*s, g*zw, h*(2*H), (2*M + U)*I
	second: s ~ s; second: H2 ~ 2*H; second: I ~ I
	E ~ ss - IU
	sE, F, gqE, Iv = E*s, E*E, E*gq, v*I
	H2j, UF, e, z = H2*(sE + Iv), U*F, gqE*F, w*F
	second: j ~ sE + Iv
	k ~ j + sE`
const quadAddEnd384 = `
	Hk, vk, en, C = (H2j - F)*k, v*k, e*n, zc*by
	X ~ UF + vk; N ~ Hk + en`

// join384 takes R = T[3] to −(4R + T[l]) for l = 2, 1, 0, at the scale f = 2·half.
func (m *program) join384(T pointPair, half sum) *waiting {
	var last [7][3]sum // of the turn before, whose places they take
	rounds := 0
	c := m.sqr(half.by(2))
	cube := m.mul(c, half)
	v := map[string]sum{"X": T.x.lane(3), "N": T.n.lane(3), "z": unity(), "e": unity(), "C": c}
	p := &laneLines{program: m, now: v, round: func(left, right sum) (product, first, second sum) {
		left, right = m.both(left, right)
		now := [3]sum{m.mul(left, right), left, right}
		for i := range now {
			if now[i][0].stays = true; rounds >= 7 {
				now[i][0].after = last[rounds%7][i][0].waiting
			}
		}
		last[rounds%7] = now
		rounds++
		return now[0], left, right
	}}
	for l := int64(2); l >= 0; l-- {
		end := oneIf(l == 0)
		v["x"], v["n"], v["zw"] = T.x.lane(l), T.n.lane(l), v[[]string{"z", "C"}[end]]
		p.run(quadAdd384)
		v["zc"], v["by"] = v[[]string{"z", "e"}[end]], []sum{c, cube}[end]
		p.run(quadAddEnd384)
	}
	// Now z is f²Z² and C is f³Z³/2, so that the point is (X/z, N/(4C)).
	X, N, z, C := v["X"], v["N"], v["z"], v["C"]
	left, right := m.both(X.only(lane0).and(N.only(lane1)).and(z.only(lane2)), C.by(4).only(lane0|lane2).and(z.only(lane1)))
	return m.mul(left, right)[0].waiting
}

func init() { lanes384.routines = append(lanes384.routines, base384) }

func base384(f *file) {
	m, result := lanesComb384()
	result.readBy = never
	f.line("\t.p2align 6, 0xcc\ntext fastp_text384")
	shape384.begin(f, m, "fastp384_comb", paths(m.order(result)), early384)
	f.label("end")
	g := &rows{graph: newGraph()}
	packed384(g, m.each(func(k int) *value { return g.load(result.address().Offset(32*k), result.ranges(k)) }))
	g.emit(f, &maskSet{})
	m.leave(f)
	f.line("text fastp_text_end384") // the steps ask for their own texts
	shape384.writeTable(f)
}

// carried384 is a number below 2^384 in limbs of 48 bits. What stands above bit 384 comes back as a multiple of 2^384 − p,
// twice: if the first time carries out, little is left below.
func carried384(g *graph, c element) element {
	for round := range 3 {
		for k := range 7 {
			c[k], c[k+1] = g.low(c[k], 48), g.add(c[k+1], g.sar(c[k], 48))
		}
		if round < 2 {
			top := argued(g.sar(c[7], 48), func(l int) span { return span{0, c[7].ranges[l].hi >> 48} }) // the number is not negative
			c[0], c[2], c[7] = g.sub(g.add(c[0], top), g.shl(top, 32)), g.add(g.add(c[2], top), g.shl(top, 32)), g.low(c[7], 48)
		}
	}
	argued(c[7], func(int) span { return span{0, 1<<48 - 1} }) // the third round has nothing to carry out
	return c
}

// packed384 writes three lanes as six words each to R12.
func packed384(g *rows, c element) {
	c = carried384(g.graph, c)
	var w [6]*value
	for i := range w {
		k, down := i/3*4+i%3, 16*(i%3)
		w[i] = g.op("VPADDQ", nothing, allLanes, nil, g.shr(c[k], down), g.op("VPSLLQ", 48-down, allLanes, nil, nil, c[k+1], unknown), unknown)
	}
	for i := range 3 {
		for _, j := range []int{0, 2} {
			g.store(g.turnOne([4]*value(w[j:]), int64(i)), at(6*i+j, R12))
		}
	}
}
