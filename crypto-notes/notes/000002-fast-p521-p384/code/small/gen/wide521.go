package main

import (
	"crypto/elliptic"
	"math/big"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]G on P-521 by a comb in eight lanes, for Zen 5. With the signs of look.go over 528 places, lane l has the places
// 8u + l, in eleven sets of six teeth. So [k]G = Σ 2^l·A[l], where A[l] is a sum of eleven leaves, and STEP joins the
// lanes. Four levels of sums change the sign; the leaves 8 and 9 pass one of them, and leaf 10 two.
var shapeWide = &combShape{laneField: wide521, curve: elliptic.P521(), sets: 11, leaves: 11, signs: 528, scale: -3,
	set:  func(leaf int) int { return leaf },
	twin: func(int) int { return nothing },
	teeth: func(leaf, lane int) (places []int, first int) {
		for i := range 6 {
			places = append(places, 8*(6*leaf+i)+lane)
		}
		return places, 0
	},
	below:  func(_, lane int) int { return lane },
	turned: func(leaf, _ int) bool { return leaf == 8 || leaf == 9 },
	negate: shape521.negate}

// combWide adds up the leaves, at a scale F that all lanes share. The last three levels double it, which the table allows for.
func combWide() (m *program, x, n, F, FF *waiting) {
	m = &program{laneField: wide521, slotsAt: shapeWide.slotsAt()}
	p, f := m.level(shapeWide.entries(m), true)
	for range 2 {
		var q sum
		p, q = m.level(p, false)
		f = m.mul(q, f)
	}
	l, scale := m.others(m.mul(xApart(p), f))
	a := m.alone(p, l)
	steps8(a.of[0], m.group)
	return m, m.hold(a.x, carriedSum), m.hold(a.n, carriedSum), scale[0].waiting, m.sqr(scale)[0].waiting
}

// steps8 checks R ← 2R + T, which fails if R = T or 2R + T = 0 (fastp_step); no T is zero, as chord has checked. All lanes
// have the same places. Since |m| < n < 2^521, the top tooth has one sign in lane 7, + by symmetry, and the other in the
// lanes below. So it adds 2^520 to each R and 2^521 to R − T, and only the lower places are free. The last 2R + T is m.
// The theorem on the text is Base.correct in proofs/NistP/Routines/Wide521.
func steps8(lane []int, n *big.Int) {
	lower, top := signs{lane[:len(lane)-1]}, new(big.Int).Lsh(big.NewInt(1), 520)
	require(lane[len(lane)-1] == 520, "the top tooth")
	never := func(places signs, plus *big.Int, what string) {
		for j := int64(-4); j <= 4; j++ { // the sums are below 2^522
			t := new(big.Int).Mul(n, big.NewInt(j))
			require(!reach(places[0], t.Sub(t, plus)), what)
		}
	}
	R := lower
	for l := 6; l >= 0; l-- {
		never(R.and(lower), new(big.Int).Lsh(top, 1), "R can be T")
		if R = R.up(1).and(lower); l > 0 {
			never(R, top, "2R + T can be zero")
		}
	}
}

func init() { wide521.routines = append(wide521.routines, wideComb) }

// The planes for STEP, in words. It takes its state (zz, e, X, w, b) from d[15] on, with a zero before, leaves it there,
// and uses up the first 24 words. The columns have a zero before the first x and behind the last n.
const joinStride, stateAt, columnX, columnN, columns = 48, 15, 32, 40, 7

// wideEnd521 turns what STEP leaves, the point (X/(zz·F²), N/(2e·F³)), into Jacobian coordinates.
const wideEnd521 = `
	eF, zF, ne = e*F, zz*FF, n*e
	N ~ w - ne
	X, Y, Z = (2*X)*eF, N*zz, (2*eF)*zF`

// wideEnd writes these lines for S = (zz, e, X, w), with lanes chosen by hand (TestLaneEnds). The upper four lanes go along.
func wideEnd(m *program, S, n, F, FF sum) *waiting {
	P := m.mul(S.from(1, 0, 1, 1), F.only(lane0).and(FF.only(lane1)).and(n.lane(0).only(lane2|lane3))) // (eF, zz·F², n[0]·e)
	left := S.lane(2).by(2).only(lane0).and(S.lane(3).less(P.lane(2)).only(lane1)).and(P.lane(0).by(2).only(lane2 | lane3))
	return m.mul(left, P.from(0, 0, 1, 1).only(lane0|lane2|lane3).and(S.lane(0).only(lane1)))[0].waiting
}

func wideComb(f *file) {
	m, x, n, F, FF := combWide()
	for _, r := range []*waiting{x, n, F, FF} {
		r.place = m.slotsAt
		m.slotsAt += m.slotBytes()
	}
	body := x86File()
	body.forIFMA = true
	slots, planes := m.run(body, m.order(x, n, F, FF)), m.slotsAt // the planes take the place of the slots
	plane := func(k, word int) Mem { return byteAt(planes+8*(joinStride*k+word), RSP) }

	end := &program{laneField: wide521, slotsAt: planes + 8*joinStride*11 + m.slotBytes()}
	held := func(x *waiting) sum { return end.given(x.place, func(k int) span { return x.limbs[k] }) }
	require(!F.raised && !FF.raised, "raised")
	S := end.given(end.slotsAt-m.slotBytes(), m.fresh)
	result := wideEnd(end, S, held(n), held(F), held(FF))
	last := x86File()
	last.forIFMA = true
	frame := max(slots, end.run(last, end.order(result)))

	f.line("\t.p2align 3, 0xcc\ntext fastp_text521") // the callers take it as an array of words
	m.enter(f, "fastp521_comb_zen5", frame, "BASE on P-521 in eight lanes: SI points to the scalar, DI to the result.")
	shapeWide.digits(f)
	f.line("%s", strings.TrimSuffix(body.String(), "\n"))
	f.label("join")
	f.note("R is lane 7, over 1: the state is 1, 1, its x and n, and the x of lane 6")
	g, masks := halvedGraph(), maskSet{}
	for k := range 11 {
		require(max(x.limbs[k].hi, n.limbs[k].hi) <= m.fresh(k).hi && min(x.limbs[k].lo, n.limbs[k].lo) >= 0, "the points have grown")
		pick := func(a, b *value, from ...int64) *value {
			return g.op("VPERMT2Q", nothing, allLanes, a, g.eight(func(l, h int) int64 { return from[l+4*h] }), b, unknown)
		}
		X, N := g.load(x.address().Offset(64*k), x.ranges(k)), g.load(n.address().Offset(64*k), n.ranges(k))
		zero, one := g.zero(), g.eight(func(l, h int) int64 { return int64(oneIf(k == 0 && l == 1 && h == 0)) })
		g.store(pick(pick(X, N, 0, 0, 0, 0, 0, 7, 15, 6), one, 8, 8, 8, 9, 9, 5, 6, 7), plane(k, stateAt-3))
		g.store(zero, plane(k, columnX-8))
		g.store(X, plane(k, columnX))
		g.store(pick(N, zero, 0, 1, 2, 3, 4, 5, 6, 8), plane(k, columnN))
	}
	g.emit(f, &masks)
	f.MOVQ(R13, RBX)
	f.line("\t.cfi_def_cfa_register %%rbx")
	f.LEAQ(plane(0, 0), R9)
	f.LEAQ(plane(0, columnX+columns-2), R11)
	f.LEAQ(plane(0, columnN+columns-1), R13)
	f.MOVL(I32(columns), R10L)
	f.CALL(unitAt("ifma521wide_step"))
	f.label("end")
	f.MOVQ(RBX, R13)
	f.line("\t.cfi_def_cfa_register %%r13")
	for k := range 11 {
		f.VMOVDQU(plane(k, stateAt), Y0)
		f.VMOVDQU(Y0, S[0].address().Offset(64*k))
		f.VMOVDQU(Y0, S[0].address().Offset(64*k+32))
	}
	f.line("%s", strings.TrimSuffix(last.String(), "\n"))
	lanes = 4
	rows := &rows{graph: newGraph()}
	rows.packLanes(func(k int) *value { return rows.load(result.address().Offset(64*k), result.ranges(k)) })
	rows.emit(f, &masks)
	lanes = 8
	m.leave(f)

	f.begin("ifma521wide_step", "As step8, on the planes of the frame.")
	orders[f.unit] = orders["ifma521step8"]
	before := stride
	stride = joinStride
	stepPairs(f)
	stride = before
	shapeWide.writeTable(f)
}
