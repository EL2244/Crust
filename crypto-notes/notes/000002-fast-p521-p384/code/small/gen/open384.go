package main

import (
	"crypto/elliptic"
	"math"
	"math/big"
	"os"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]P and [k]G on P-384 for verification (chapter 8), in floating point (doubles.go). Both add up table entries in columns, four
// columns side by side, and then run R = 4R + column from the top down. Digits are public, and serve as indexes.
//
// No step fails for 0 < k < n and a point of the curve, whose order is the prime n. A sum fails only on equal or opposite
// points, so it is enough that the sum and the difference of the multiples that meet are integers other than 0 and below
// n in size; each formula says why. The note's proofs have this in Models/P384Avx2/Mul.lean and Base.lean. Names in
// brackets are those of the formula catalogue.

// The frame, in places of four elements behind the rooms. [k]P has 30 for columns, 16 for tables and 8 for the entries
// picked; [k]G has 5 for columns and 32 for leaves. BP points to a state, to four columns or to one.
const fpState, fpPoint, fpScale, fpOne, fpSigns, fpColumns = fpRooms, fpRooms + 1, fpRooms + 2, fpRooms + 3, fpRooms + 4, fpRooms + 5
const fpTable, fpLeaves = fpColumns + 30, fpColumns + 5
const fpPicked = fpTable + 16
const fpPlaces = max(fpPicked+8, fpLeaves+32)
const fpFrame = fpSpills + fpBytes*fpPlaces

// fpUnits has the ranges of places, in units, where they are not 1. Writers are held to them, and readers rely on them.
var fpUnits = map[Mem]float64{fpPlace(fpPoint): 4, fpPlace(fpScale): 2, fpPlace(fpOne): 1.0 / fpUnit}

func (m *fpPlan) placed(i int) *fpHeld { return m.at(fpPlace(i)) }
func atBP(i int) Mem                   { return byteAt(fpBytes*i, RBP) }

// unity is 1.
func (m *fpPlan) unity() fpSum { return m.placed(fpOne).lanes()[0] }

// An fpPair is x and y, or 2y, over a denominator that is kept apart.
type fpPair struct{ x, y fpQuad }

func (m *fpPlan) pair(i int) fpPair { return fpPair{m.placed(i).lanes(), m.placed(i + 1).lanes()} }

// planeEntry takes (x, y) to a state of the slope plane at BP (plane-entry-affine-5m6s), kept as (H, K − H, S, η). D is
// the division polynomial ψ3, and N is 2·(2y)³ times the y of 2P. So H = −N·g², K − H = N², S = −D³ and η = 12yN vanish only
// at points of order 2, 3 or 4, and the curve has none.
func planeEntry() (m fpPlan) {
	v := fpElements{"one": m.unity()}
	m.placed(fpPoint).names(v, "x", "y")
	m.lines(fpPlaced{"state": m.at(atBP(0))}).elements(`
		xx, yy = x*x, y*y
		M, g ~ 3*xx - 3*one, 4*yy
		xg, MM, gg = (3*x)*g, M*M, g*g
		D ~ xg - MM
		MD, DD = M*D, D*D
		N ~ 2*MD - gg
		NN, MDN, DDD, yN = N*N, MD*N, DD*D, (2*y)*N
		state: H, t, S, η = NN - 2*MDN, NN, -DDD, 6*yN`, v)
	return m
}

// planeDoubling is plane-dbl-one-sum-4m4s with other signs, in place. It gives the state of 2P times a factor, with F for N and e for D,
// which vanish only at points of order 8 or 6.
func planeDoubling() (m fpPlan) {
	state, v := m.at(atBP(0)), fpElements{}
	state.names(v, "H", "t", "S", "η") // t is −t of the formula, and K′ − H′ is F²
	m.lines(fpPlaced{"state": state}).elements(`
		w, e ~ H - S, H + t - S
		tt, ww, ee, Se = t*t, w*w, e*e, S*e
		F ~ ww - Se
		state: H, t, S, η = tt*F, F*F, ee*(-Se), η*F`, v)
	return m
}

// multiples reads P and 3P off the states of 2^(48i)·P with i = 2l + odd in lane l (plane-multiples-5m1s). Their
// denominator is q/g; its cube is y over the true y, and neither y = 108·H·t·S nor g is 0.
func (m *fpPlan) multiples(odd int) (p [2]fpPair, q, g fpQuad) {
	var s [4]fpQuad
	for l := range 4 {
		state := m.placed(fpColumns + 2*l + odd).lanes()
		for j := range s {
			s[j][l] = state[j]
		}
	}
	v := fpQuads{}
	for j, name := range []string{"H", "t", "S", "η"} {
		v[name] = m.hold(s[j]).lanes()
	}
	m.lines(nil).quads(`
		l ~ H - t
		b ~ 6*(3*H)*(-2*t)
		x = 3*l*l + 12*S*(-t)
		y = b*(3*S)
		x3 ~ x - b
		y3 = b*(3*H + 3*t - 3*S)
		q ~ x*x - 2*l*y
		g = η*η; g = g*η; g = g*S`, v)
	return [2]fpPair{{v["x"], v["y"]}, {v["x3"], v["y3"]}}, v["q"], v["g"]
}

// pairTables makes B − 3A, B − A, B + A, B + 3A and the same from 3B in each lane, with B = 2^48·A, and twice the
// denominator of all 32. The multiples d ± 2^48·d′ with d, d′ in {1, 3} are odd and small.
func pairTables() (m fpPlan) {
	a, qa, ga := m.multiples(0)
	b, qb, gb := m.multiples(1)
	over := func(f fpQuad, p *[2]fpPair) {
		f2 := m.sqr(f)
		f3 := m.mul(f2, f)
		for i := range p {
			p[i] = fpPair{m.mul(p[i].x, f2), m.mul(p[i].y, f3)}
		}
	}
	over(m.mul(ga, qb), &a)
	over(m.mul(gb, qa), &b)
	d := func(i int) fpQuad { return b[i/2].x.less(a[i%2].x) }
	v := fpQuads{"d0": d(0), "d1": d(1), "d2": d(2), "d3": d(3), "qa": qa, "qb": qb, "xa0": a[0].x, "xa1": a[1].x}
	m.lines(nil).quads("d01 = d0*d1; d23 = d2*d3; all = d01*d23; q = qa*qb; own = q*all", v)
	next := v["own"].from(1, 0, 3, 2)
	v["others"] = m.mul(next, m.mul(v["own"], next).from(2, 3, 0, 1))
	m.lines(fpPlaced{"scale": m.placed(fpScale)}).quads(`
		scale: F ~ 2*own*others
		r0 = d23*others; r1 = d01*others
		t = all*others; t2 = t*t; t3 = t2*t
		xa0 = xa0*t2; xa1 = xa1*t2`, v)
	rest, xa, t2, t3 := []fpQuad{v["r0"], v["r1"]}, []fpQuad{v["xa0"], v["xa1"]}, v["t2"], v["t3"]
	for h := range 2 {
		xb, yb := m.mul(b[h].x, t2), m.mul(b[h].y, t3)
		for k := range 2 {
			cofactor := m.mul(d(2*h+1-k), rest[h])
			for i, sign := range []int{-1, 1} {
				at := fpTable + 2*(4*h+[]int{1 - k, 2 + k}[i])
				m.lines(fpPlaced{"x": m.placed(at), "y": m.placed(at + 1)}).quads("l = rise*c; x: x = l*l - xb - xa; y: y = l*(xb - x) - yb",
					fpQuads{"rise": b[h].y.less(a[k].y.by(sign)), "c": cofactor, "xa": xa[k], "xb": xb, "yb": yb})
			}
		}
	}
	return m
}

// column stores x, 2y, the denominator d, d² and d³ from place 0 of to on.
func (m *fpPlan) column(p fpPair, d0, d1 fpQuad, to func(int) Mem) {
	m.carry(p.x, m.at(to(0)))
	m.carry(p.y, m.at(to(1)))
	d := m.mulTo(d0, d1, m.at(to(2)))
	m.mulTo(m.mulTo(d, d, m.at(to(3))), d, m.at(to(4)))
}

// columnSums adds an entry of each table, as (a + b) + (c + d). Table j gives 2^(96j) times an odd number
// below 2^50, so that all sums and differences are odd, but for a common power of two, and below 2^340.
func columnSums() (m fpPlan) {
	a, b, c, d := m.pair(fpPicked), m.pair(fpPicked+2), m.pair(fpPicked+4), m.pair(fpPicked+6)
	v := fpQuads{"xa": a.x, "ya": a.y, "xb": b.x, "yb": b.y, "xc": c.x, "yc": c.y, "xd": d.x, "yd": d.y}
	m.lines(nil).quads(`
		T = (xb - xa)*(xd - xc); T2 = T*T; T3 = T2*T
		l = (yb - ya)*(xd - xc); s = (xa + xb)*T2; xu ~ l*l - s; yu ~ (s - 2*xu)*l - (ya + yb)*T3
		l = (yd - yc)*(xb - xa); s = (xc + xd)*T2; xv ~ l*l - s; yv ~ (s - 2*xv)*l - (yc + yd)*T3
		h = xv - xu
		r = yv - yu
		hh = h*h
		s = (xu + xv)*(2*hh)
		x ~ r*r - 2*s
		A = r*(s - x); hhh = hh*h
		y ~ 2*A - 4*(yu + yv)*hhh`, v)
	m.column(fpPair{v["x"], v["y"]}, v["T"], v["h"], atBP)
	return m
}

// level adds neighbours over one denominator, which takes the factor E: lift times the differences of their x. From y it
// gives −2y over E, and from 2y it gives −y over 2E (level-2-pairs-y-to-2y, level-2-pairs-2y-to-y).
func (m *fpPlan) level(p []fpPair, from2y bool, lift *fpQuad) (sums []fpPair, E fpQuad) {
	var h, cofactor []fpQuad
	for i := 0; i < len(p); i += 2 {
		h = append(h, p[i].x.less(p[i+1].x))
	}
	switch {
	case len(h) == 4:
		h01, h23 := m.mul(h[0], h[1]), m.mul(h[2], h[3])
		cofactor = []fpQuad{m.mul(h[1], h23), m.mul(h[0], h23), m.mul(h[3], h01), m.mul(h[2], h01)}
		E = m.mul(cofactor[3], h[3])
	case len(h) == 2 && lift != nil:
		cofactor = []fpQuad{m.mul(h[1], *lift), m.mul(h[0], *lift)}
		E = m.mul(h[1], cofactor[1])
	case len(h) == 2:
		cofactor, E = []fpQuad{h[1], h[0]}, m.mul(h[0], h[1])
	case lift != nil:
		cofactor, E = []fpQuad{*lift}, m.mul(h[0], *lift)
	default:
		E = h[0]
	}
	E2 := m.sqr(E)
	E3 := m.mul(E2, E)
	for i := range h {
		a, b := p[2*i], p[2*i+1]
		U := a.y.less(b.y)
		if cofactor != nil {
			U = m.mul(U, cofactor[i])
		}
		v := fpQuads{"xa": a.x, "ya": a.y, "xb": b.x, "yb": b.y, "U": U, "E2": E2, "E3": E3}
		if from2y {
			m.lines(nil).quads("T = (xa + xb)*(2*E2); x = U*U - 2*T; held: y ~ U*(x - T) + (ya + yb)*(2*E3)", v)
		} else {
			m.lines(nil).quads("T = (xa + xb)*E2; x = U*U - T; held: y ~ U*(2*x - T) + (ya + yb)*E3", v)
		}
		sums = append(sums, fpPair{v["x"], v["y"]})
	}
	return sums, E
}

// fpTree adds the eight leaves of an even column, U + V, and twice the sum A of those of the next, as (A + U) + (A + V).
// Each level changes the sign. A passes one level more than U and V, so its leaves are negated first; all pass four,
// and the last sign is left to the table of multiples of −G/2. A multiple is Σ c[i]·2^(8i) over i < 48. In each sum or
// difference that matters here some c[i] is odd and all are within 3, so it is not 0 and is below 2^378.
func fpTree() (m fpPlan) {
	var even, odd []fpPair
	for t := range 8 {
		p := m.pair(fpLeaves + 16 + 2*t)
		even, odd = append(even, m.pair(fpLeaves+2*t)), append(odd, fpPair{p.x, p.y.by(-1)})
	}
	u, z0 := m.level(even, false, nil)
	a, z1 := m.level(odd, false, nil)
	a, E := m.level(a, true, nil)
	// A comes out over fa, and U and V over 2·fu: each last level takes the other's denominator as its lift. That of A gets
	// y doubled, so that it too has the factor 2. Then all three lie over 2·fa·fu.
	fa := m.mul(m.mul(E, z1).by(2), a[0].x.less(a[1].x))
	fu := m.mul(z0, m.mul(u[0].x.less(u[1].x), u[2].x.less(u[3].x)))
	A, _ := m.level([]fpPair{{a[0].x, a[0].y.by(2)}, {a[1].x, a[1].y.by(2)}}, true, &fu)
	u, _ = m.level(u, true, &fa)
	v, E := m.level([]fpPair{A[0], u[0], A[0], u[1]}, false, nil)
	v, h := m.level(v, true, nil)
	m.column(fpPair{v[0].x, v[0].y.by(-2)}, m.mul(m.mul(fa, fu), E).by(4), h, func(i int) Mem { return fpPlace(fpColumns + i) })
	return m
}

// The chain keeps R = (X/Z², −N/(2Z³)) with N = a2 − 2·a1, and L = 3X² + aZ⁴ = P1 − P2, on the curve on which the scale
// is 1. BP points to a column.
func (m *fpPlan) chain(column, text string) {
	sums, point, v := m.placed(fpState), m.placed(fpPoint), fpElements{"one": m.unity()}
	m.placed(fpScale).names(v, "F", "F1", "F2", "F3") // all alike
	sums.names(v, "a1", "a2", "P1", "P2")
	point.names(v, "X", "Z")
	for i, name := range strings.Fields(column) {
		v[name] = m.alone(atBP(i))
	}
	m.lines(fpPlaced{"sums": sums, "point": point, "column": m.placed(fpColumns)}).elements(text, v)
}

func chainStart() (m fpPlan) {
	m.chain("x y2 d dd", `
		FF, idle1, idle2, idle3 = F*F, F1*F1, F2*F2, F3*F3
		q = FF*dd
		L = (3*x - 3*q)*(x + q)
		sums: a1, a2, P1, P2 ~ 0*L, -y2, L, 0*L
		point: X, Z ~ x, d`)
	return m
}

// chainStep is (2R + B) + 2R in eight rounds (win4-full-8r4-twice-ready). It needs 2R ± B, B and 4R + B. For [k]P all
// are Σ c[i]·2^(48i) over i < 8 with odd c[i], up to 2^47 + 1 in 2R ± B; for [k]G they are Σ c[i]·2^(8i) with odd c[i], up
// to 129. So they are odd and below n. The last 4R + B is k or k − n, or 2k − n halves of G.
func chainStep() (m fpPlan) {
	m.chain("x y2 d dd ddd", `
		N, L ~ a2 - 2*a1, P1 - P2
		g, Z1, A = N*N, Z*N, L*L
		b, q, gg, Zd = X*g, Z1*Z1, g*g, Z1*(2*d)
		LA, U, xq, Z3 = L*(A - 3*b), (A - 2*b)*dd, x*q, Z1*q
		h ~ xq - U
		S, Zy, hh, Zh = (2*LA + gg)*ddd, Z3*y2, h*h, Zd*h
		r ~ S - Zy
		rr, V, J = r*r, (2*U)*(2*hh), h*(4*hh)
		e ~ rr - J - 3*V
		t, re, ee, Z = (2*S)*J, r*e, e*e, Zh*e
		K ~ t - re
		KK, W, G, Kt = K*K, V*ee, e*ee, K*t
		en ~ KK - G - 3*W
		point: X, Z ~ KK - G - 2*W, Z
		sums: a1, a2, P1, P2 = K*en, G*t, en*(3*KK - 2*G - 3*W), Kt*G`)
	return m
}

// chainEnd leaves the Jacobian coordinates in the place of the first column.
func chainEnd() (m fpPlan) {
	m.chain("", "column: X, Y, Z = X*(4*one), (2*a1 - a2)*(4*one), Z*(2*F)")
	return m
}

// fpEntry is entry i of table t, whose teeth are the places 8(6t + u). The top one has +, and tooth u if bit u is set.
func fpEntry(t, i int) (x, y *big.Int) {
	n, m := elliptic.P384().Params().N, new(big.Int)
	for u := range 6 {
		m.Add(m, new(big.Int).Lsh(big.NewInt(int64(2*((i|32)>>u&1)-1)), uint(8*(6*t+u))))
	}
	return elliptic.P384().ScalarBaseMult(m.Mod(m.Mul(m, new(big.Int).Rsh(n, 1)), n).Bytes())
}

// fpLimbs gives limbs within 2^47.
func fpLimbs(x *big.Int) (limbs [8]float64) {
	x = new(big.Int).Set(x)
	for i := range limbs {
		x.Add(x, new(big.Int).Lsh(big.NewInt(1), uint(48*i+47)))
	}
	x.Mod(x, p384)
	for i := range limbs {
		limbs[i] = float64(int64(fpBits(x, 48*i, 48)) - 1<<47)
	}
	return limbs
}

func spreadBits(x uint64) Mem    { return fpConstant([4]uint64{x, x, x, x}) }
func spreadNumber(x float64) Mem { return spreadBits(math.Float64bits(x)) }

// The place of the signs also keeps the address of the result and a vector of signs.
var fpResult, fpMinus = fpPlace(fpSigns).Offset(64), fpPlace(fpSigns).Offset(96)

// fpEnter makes the frame, and writes 1, also as the scale, and a zero behind the six words of signs, which the last leaf reads and masks.
func fpEnter(f *file) {
	f.MOVQ(RSP, R13)
	f.line("\t.cfi_def_cfa_register %%r13")
	f.SUBQ(imm32(fpFrame), RSP)
	f.ANDQ(I32(-32), RSP)
	f.LEAQ(byteAt(128, RSP), RBX)
	f.MOVQ(RDI, fpResult)
	f.VMOVUPD(spreadNumber(1), Y0)
	for i := range 8 {
		f.VMOVUPD(Y0, fpPlace(fpOne).Offset(32*i))
		f.VMOVUPD(Y0, fpPlace(fpScale).Offset(32*i))
		f.VXORPD(X0, X0, X0)
	}
	f.VMOVQ(X0, fpPlace(fpSigns).Offset(48))
	f.label("signs")
}

// fpLeave runs the chain from column top down.
func fpLeave(f *file, top int) {
	f.MOVL(imm32(top), R10L)
	f.CALL(unitAt("open384chain"))
	f.MOVQ(R13, RSP)
	f.line("\t.cfi_def_cfa_register %%rsp")
	f.RET()
}

// fpPick writes a look-up for four lanes. digit leaves a digit of so many bits in a register. Its top bit gives the sign,
// and the others, complemented for minus, the entry, in the table at DX. The limbs of x and y lie stride bytes apart.
func fpPick(f *file, bits, stride int, digit func(lane int, to GPPhysical)) {
	from := []GPPhysical{RAX, RCX, R8, R9}
	for l, r := range from {
		digit(l, r)
		f.RORXQ(imm8(bits-1), r, R11)
		f.ANDL(imm8(1), R11L)
		f.DECQ(R11)
		f.XORQ(R11, r)
		f.ANDL(imm8(1<<(bits-1)-1), r.As32())
		f.IMUL3Q(imm32(16*stride), r, r)
		f.SHLQ(imm8(63), R11)
		f.MOVQ(R11, fpMinus.Offset(8*l))
	}
	f.VMOVUPD(fpMinus, Y2)
	for i := range 16 {
		f.VMOVSD(byteAt(stride*i, RDX).Idx(RAX, 1), X0)
		f.VMOVHPD(byteAt(stride*i, RDX).Idx(RCX, 1), X0, X0)
		f.VMOVSD(byteAt(stride*i, RDX).Idx(R8, 1), X1)
		f.VMOVHPD(byteAt(stride*i, RDX).Idx(R9, 1), X1, X1)
		f.VINSERTF128(imm8(1), X1, Y0, Y0)
		if i >= 8 {
			f.VXORPD(Y2, Y0, Y0)
		}
		f.VMOVUPD(Y0, byteAt(32*i, RDI))
	}
	f.RET()
}

// openRoutines writes both routines, with what they share between them. The caller probes the stack (routines.go); nothing
// clears it, since all is public.
func openRoutines(f *file) {
	for _, r := range routines("OPEN", 384) {
		takesStack(r.symbol, fpFrame+32+24) // the frame, its alignment and three return addresses
	}
	n, w := elliptic.P384().Params().N, []GPPhysical{R8, R9, R10, R11, RAX, RCX}
	orderWord := func(i, down int) U64 { return U64(fpBits(n, 64*i+down, 64)) }

	f.begin("fastp384_open_base", "BASE: [k]G for the scalar at SI, as X, Y and Z at DI. With s = k + (2^384 − 1 − n)/2, the sum of ±2^i by",
		"the bits of s is 2k − n. Place 8m + c is of column c and table m/6.")
	fpEnter(f)
	for i, r := range w {
		f.MOVQ(^orderWord(i, 1)&^U64(oneIf(i == 5)<<63), r)
		[]func(Op, Op){f.ADDQ, f.ADCQ}[min(i, 1)](at(i, RSI), r)
		f.MOVQ(r, fpPlace(fpSigns).Offset(8*i))
	}
	f.label("leaves")
	f.LEAQ(fpPlace(fpLeaves), RDI)
	clear32(f, R10)
	f.label("column")
	f.LEAQ(fpPlace(fpSigns), RBP)
	f.LEAQ(codeAt("Lopen384table"), RDX)
	f.label("leaf")
	f.CALL(unitAt("open384leaf"))
	f.ADDQ(imm32(2*fpBytes), RDI)
	f.ADDQ(imm32(32*128), RDX)
	f.ADDQ(imm8(6), RBP)
	f.LEAQ(fpPlace(fpSigns).Offset(48), RAX)
	f.CMPQ(RBP, RAX)
	f.JNE(f.to("leaf"))
	f.XORL(imm8(1), R10L)
	f.JNE(f.to("column"))
	m := fpTree()
	m.emit(f, false)
	fpLeave(f, 3)

	f.begin("open384leaf", "The entries for the columns 2l + R10, by the six bytes at BP, to DI. A product gathers one bit of each byte.")
	f.SHRXQ(R10, ptr(RBP), RSI)
	fpPick(f, 6, 8, func(l int, r GPPhysical) {
		f.RORXQ(imm8(2*l), RSI, r)
		f.ANDQ(spreadBits(0x0101_0101_0101), r)
		f.IMULQ(spreadBits(1<<40|1<<33|1<<26|1<<19|1<<12|1<<5), r)
		f.SHRQ(imm8(40), r)
		f.ANDL(imm8(63), r.As32())
	})

	for _, leaf := range []struct {
		name, doc string
		g         *fpGraph
	}{{"mul", "Four products of the elements at SI − 128 and DX − 128 to DI − 128.", fpProduct()},
		{"carry", "Carries the elements at SI − 128 to DI − 128.", fpCarry()}} {
		f.begin("open384"+leaf.name, leaf.doc, "See gen/doubles.go. Keeps all general registers.")
		f.timed("open384"+leaf.name, []int{}, func() { leaf.g.emit(f) })
		f.RET()
	}

	f.begin("open384chain", "R = 4R + column, from column R10 down. Four columns take five places.")
	for k, m := range []fpPlan{chainStart(), chainStep()} {
		if k == 1 {
			f.label("next")
			f.DECL(R10L)
		}
		f.MOVL(R10L, EAX)
		f.SHRL(imm8(2), EAX)
		f.IMUL3Q(imm32(5*fpBytes-32), RAX, RAX)
		f.LEAQ(fpPlace(fpColumns).Idx(RAX, 1), RBP)
		f.LEAQ(ptr(RBP).Idx(R10, 8), RBP)
		m.emit(f, false)
	}
	f.TESTL(R10L, R10L)
	f.JNE(f.to("next"))
	m = chainEnd()
	m.emit(f, false)
	f.label("words")
	require(fpUnit < 1<<51 && rat(1.01*fpUnit*0x1p336).Cmp(new(big.Rat).SetInt(p384)) < 0, "a result may reach p")
	f.note("limbs as integers; a number is below p in size, and takes p if it is negative")
	f.LEAQ(fpPlace(fpColumns), RSI)
	for i := range 8 {
		f.VMOVUPD(spreadNumber(0x1.8p52), Y1)
		f.VADDPD(byteAt(32*i, RSI), Y1, Y0)
		f.VPSUBQ(Y1, Y0, Y0)
		f.VMOVUPD(Y0, byteAt(32*i, RSI))
	}
	fetch(f, fpResult, RDI)
	f.MOVL(I32(3), R9L)
	f.label("coordinate")
	clear32(f, RAX)
	for i := range 8 {
		f.ADDQ(byteAt(32*i, RSI), RAX)
		if i < 7 { // two bytes too many, which the next limb writes over
			f.MOVQ(RAX, byteAt(6*i, RDI))
			f.SARQ(imm8(48), RAX)
		}
	}
	f.MOVL(EAX, byteAt(42, RDI))
	f.SARQ(imm8(32), RAX)
	f.MOVW(AX, byteAt(46, RDI))
	f.SARQ(imm8(16), RAX)
	f.MOVL(EAX, ECX)
	f.MOVQ(RAX, RDX)
	f.SHLQ(imm8(32), RDX)
	f.LEAQ(ptr(RAX).Idx(RAX, 1), R8)
	for i, r := range []Register{RCX, RDX, R8, RAX, RAX, RAX} {
		[]func(Op, Op){f.ADDQ, f.ADCQ}[min(i, 1)](r, at(i, RDI))
	}
	f.ADDQ(imm8(8), RSI)
	f.ADDQ(imm8(48), RDI)
	f.DECL(R9L)
	f.JNE(f.to("coordinate"))
	f.RET()
	f.line("Lopen384own:")

	f.begin("fastp384_open_times", "TIMES: [k]P for the scalar at SI and the affine point at DX. With m = k or k − n, whichever is odd, and s = (m + 2^384 − 1)/2,",
		"the sum of ±2^i by the bits of s is m. Table j and column c take the places 96j + 2c and 96j + 48 + 2c, and those above them.")
	fpEnter(f)
	f.MOVQ(ptr(RSI), RBP)
	f.ANDL(imm8(1), EBP)
	f.DECQ(RBP)
	for i, r := range w {
		f.MOVQ(orderWord(i, 0), r)
		f.ANDQ(RBP, r)
		f.NOTQ(r)
	}
	for i, r := range w {
		[]func(Op, Op){f.ADDQ, f.ADCQ}[min(i, 1)](at(i, RSI), r)
	}
	f.SBBQ(RBP, RBP)
	for i, r := range w {
		f.SHRQ(imm8(1), append(w, RBP)[i+1], r)
		f.MOVQ(r, fpPlace(fpSigns).Offset(8*i))
	}
	f.label("point")
	require(1<<48 <= fpUnits[fpPlace(fpPoint)]*fpUnit, "the limbs of the point")
	f.note("x, y, x, y: six bytes under the upper bits of 2^52")
	f.VMOVUPD(spreadNumber(0x1p52), Y1)
	for i := range 8 {
		f.VMOVQ(byteAt(min(6*i, 40), RDX), X0)
		f.VPINSRQ(imm8(1), byteAt(48+min(6*i, 40), RDX), X0, X0)
		if i == 7 {
			f.VPSRLQ(imm8(16), X0, X0)
		}
		f.VINSERTI128(imm8(1), X0, Y0, Y0)
		f.VPBLENDW(U8(0x88), Y1, Y0, Y0)
		f.VSUBPD(Y1, Y0, Y0)
		f.VMOVUPD(Y0, fpPlace(fpPoint).Offset(32*i))
	}
	f.LEAQ(fpPlace(fpColumns), RBP)
	m = planeEntry()
	m.emit(f, false)
	f.note("the states of 2^(48i)·P, in the place of the columns")
	f.MOVL(I32(7), R10L)
	f.label("state")
	for i := range 8 {
		f.VMOVUPD(byteAt(32*i, RBP), Y0)
		f.VMOVUPD(Y0, byteAt(fpBytes+32*i, RBP))
	}
	f.ADDQ(imm32(fpBytes), RBP)
	searching := os.Getenv("PIECES") != "" // tools/order times a few doublings and one step
	f.MOVL(imm32(48-42*oneIf(searching)), R11L)
	f.label("double")
	m = planeDoubling()
	m.emit(f, true)
	f.DECL(R11L)
	f.JNE(f.to("double"))
	f.DECL(R10L)
	f.JNE(f.to("state"))
	if searching {
		fpLeave(f, 1)
	}
	m = pairTables()
	m.emit(f, false)
	f.LEAQ(fpPlace(fpColumns), RBP)
	clear32(f, R10)
	f.label("four")
	for j := range 4 {
		f.LEAQ(fpPlace(fpSigns).Offset(12*j).Idx(R10, 1), RSI)
		f.LEAQ(fpPlace(fpTable).Offset(8*j), RDX)
		f.LEAQ(fpPlace(fpPicked+2*j), RDI)
		f.CALL(unitAt("open384pick"))
	}
	m = columnSums()
	m.emit(f, false)
	f.ADDQ(imm32(5*fpBytes), RBP)
	f.INCL(R10L)
	f.CMPL(R10L, imm8(6))
	f.JNE(f.to("four"))
	fpLeave(f, 23)

	f.begin("open384pick", "The entries of a table for four columns, by two bits each of the bytes at SI and SI + 6, to DI.")
	fpPick(f, 4, 32, func(l int, r GPPhysical) {
		f.MOVBLZX(ptr(RSI), r.As32())
		f.MOVBLZX(byteAt(6, RSI), R11L)
		f.RORXQ(imm8(2*l), r, r)
		f.RORXQ(imm8(2*l), R11, R11)
		f.ANDL(imm8(3), r.As32())
		f.ANDL(imm8(3), R11L)
		f.LEAQ(ptr(r).Idx(R11, 4), r)
	})
	f.line("Lopen384last:")
	for k, name := range []string{"base", "times"} {
		f.begin("fastp384_open_"+name+"_ahead", "Asks for the text.")
		first, last := []string{"Lfastp384_open_base", "Lopen384mul"}[k], []string{"Lopen384own", "Lopen384last"}[k]
		f.LEAQ(codeAt(LabelRef(first)), RAX)
		f.line("\tmovl $((%s - %s + 127) >> 7), %%r9d", last, first)
		f.JMP(unitAt("ask"))
	}

	f.line("\trodata\n\t.p2align 6\nLopen384table:")
	for i := range 8 * 32 {
		x, y := fpEntry(i/32, i%32)
		for _, c := range []*big.Int{x, y} {
			var bits []any
			for _, limb := range fpLimbs(c) {
				bits = append(bits, math.Float64bits(limb))
			}
			f.line("\t.quad %#x, %#x, %#x, %#x, %#x, %#x, %#x, %#x", bits...)
		}
	}
	fpData(f)
	f.line("\tlate")
}
