package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
)

// [k]P on P-521 for AArch64, by windows of six bits over one table (chapter 4).
//
// K is the odd one of k and n − k. With bit 522 set, the bits 6i + 1 to 6i + 6 of K give v and the odd digit d = 2v − 63,
// for i < 87, and K is the sum of all d·64^i. The top digit is positive. The table has the odd multiples of P up to 63.
//
// No addition meets equal or opposite points. Digit d is added to 64m·P, where m ≥ 1 is the number that the digits above
// it make. So 64m, 64m + d and 64m − d must not be multiples of n. All are positive.
//   - For i > 0 they are at most n/64 + 128.
//   - For i = 0, 64m + d is K < n, and 64m < 2n is even. 64m − d = n needs K = n + 2d with d < 0. But d is K − 64
//     modulo 128, so −d would be n − 64 modulo 128, which is 73, and no digit is that large.
//   - Doublings need points of order other than 2, and other than zero: 2^j·m is below n + 64, and even if it is above n.
//
// The table's additions are on multiples below 64. The proofs have the scheme as p521Six (Scalar/WindowSchemes.lean), the
// model in Models/P521A64/MulOne.lean and the routine's theorem in Routines/A64/Times521/Top.lean.

// Entries (x, y) over the table's denominator F0 are affine points of the curve with a = −3·F0⁴. The state stands for
// x = X/(3Z²) and y = N/(2Z³), and L = U·V − F + N² = 3x²Z⁴ + a·Z⁴ is the numerator of the tangent. The formulas are
// those of the catalogue, but for X, which is three times theirs and so spares a sum in each doubling; TestTangent521
// compares them with gen/chains. The square g = N² and the product z, which is Z, pass from step to step before they are
// added up. Each step negates the point: the start once and a window seven times, so the entries of even i are taken with
// the other sign. Products stand in an order in which none needs the one before, but for the last of an addition.
const (
	// ladder-start-frame, with A = F0² and Z = 1: F cancels N², so L = U·V = 3·(x² − A²)
	tangentStart = `
		N = -(2*y0)
		X = 3*x0
		U ~ x0 + A
		V = 3*x0 - 3*A
		g := N*N
		F ~ g`
	tangentHead = `
		g = g
		Z = z
		L = V*U - F + g
		v := X*g`
	// dbl-tangent-uvf-4m3s
	tangentDouble = tangentHead + `
		D = L*L - v
		X = 3*D + v
		G := g*g
		F := L*D
		z := Z*N
		N0 ~ 2*F + G
		N = N0
		U ~ D + N
		V = D + L - N0
		g := N*N
		F ~ F`
	// The same, and then madd-tangent-neg-7m4s. The double (X3, N0, Z·N) has X3 tripled, and (X1, N1, Z1) = (3·X3, 27·N0,
	// 3·Z·N) is the same point in the coordinates of the catalogue. hh is twice its hh, w half its W, y half its n.
	tangentDoubleAdd = tangentHead + `
		x ~ x0
		y ~ y0
		Z1 = 3*Z*N
		D = L*L - v
		X3 = 3*D + v
		X1 ~ 3*X3
		zz = Z1*Z1
		m := L*D
		H = zz*x - X1
		H2 ~ 2*H
		nz = Z1*y
		N0 = 2*m + g*g
		N3 ~ 3*N0
		N1 = 9*N3
		hh = 2*H*H
		r = 2*zz*nz - N1
		J = hh*H2
		w = hh*X1
		E0 ~ r*r - J - 6*w
		z := Z1*H2
		E = E0
		NE = E0 + N1
		X = 3*E + 6*w
		F = E*(J - r)
		N0 ~ 2*J*NE - 2*F
		N = N0
		U = E - N0
		V = E + N0 - r
		g := N*N
		F ~ F`
	// Jacobian coordinates over 6Z: (36·X/3, 216·N/2, 6Z·F0)
	tangentEnd = `
		Z = z
		Z3 = 6*Z
		Zr = Z3*F0
		Xr = 12*X
		N27 = 27*N
		Yr ~ 4*N27`
)

// oddMultiples521 is table-32-five-centres-217 for P = (x0, y, scale): xK, yK of the odd multiples K·P up to 63 over the
// denominator F0. (x, n) over Z is the point (x/Z², n/2Z³), and stays so if x, n, Z are multiplied by f², f³, f. The chain
// P, 3P, −6P, −12P, 24P, −48P gives the centres 12, 24, 36, 48, 60 and the offsets 1, 3, 5, 7. Two points over Z whose x
// differ by H have their sum and their difference over Z·f, for any multiple f of 2H: with the slope S = (f/2H)·(n ∓ n′)
// and both points taken over Z·f, x″ = S² − x − x′ and y″ = S·(x′ − x″) ∓ y′, up to the sign of S. So pairs share a
// denominator that holds all their H. TestOddMultiples521 checks the points that the remarks name.
func oddMultiples521() string {
	t := `
		# P has n = 2y and the tangent L1/n, with a = −3·A4
		between: x = x0
		between: s = scale
		f2 = s*s
		n = 2*y
		xx := x*x
		A4 = f2*f2
		L1 = 3*xx - 3*A4
		# three-common-9m6s at half its Z: P is (xa, na) and 3P is (xc, nc), over s·n·D1; L3 is the tangent
		g1 = n*n
		b1 = g1*x
		D1 = L1*L1 - 3*b1
		G1 = g1*g1
		r = L1*D1 + G1
		DD = D1*D1
		J = D1*DD
		xa = b1*DD
		na = G1*J
		xc = r*r - J - 2*xa
		e = xc - xa
		nc = 2*r*e - na
		ee = e*(e - J)
		L3 = r*nc + ee
		# ladder-double-4m4s, four times: over a further factor n the point is (b, G) = (x·n², n⁴), and minus its double (D + b, N)
		g3 = nc*nc
		b3 = g3*xc
		D3 = L3*L3 - 3*b3
		G3 = g3*g3
		N6 = 2*L3*D3 + G3
		E3 := D3*D3
		L6 = L3*N6 + E3
		g6 = N6*N6
		b6 = g6*(D3 + b3)
		D6 = L6*L6 - 3*b6
		E6 = D6*D6
		# G6 serves nothing else, so n12 = −N = −2·L·D − g² comes from (L − D)² − g², with L² = D + 3b, in one product
		f6 = L6 - D6 - g6
		n12 = f6*(f6 + 2*g6) - D6 - 3*b6 - E6
		L12 = L6*(-n12) + E6
		g12 = n12*n12
		b12 = g12*(D6 + b6)
		D12 = L12*L12 - 3*b12
		G12 = g12*g12
		N24 = 2*L12*D12 + G12
		E12 := D12*D12
		L24 = L12*N24 + E12
		g24 = N24*N24
		b24 = g24*(D12 + b12)
		D24 = L24*L24 - 3*b24
		G24 = g24*g24
		N48 = 2*L24*D24 + G24
		# P over the denominator of −6P, and −12P over that of −48P
		w3 = g3*nc
		xb = xa*g3
		nb = na*w3
		K2 = N6*n12
		K3 = K2*N24
		w24 = g24*N24
		x12b = b12*g24
		N12b = G12*w24
		# one denominator Z1 for 1, 3, 6 (by fr) and 12, 24, 48 (by fh), which holds the differences H1 of 6 and 1, H2 of 48 and 12
		H1 = D3 + b3 - xb
		H2 = D24 + b24 - x12b
		W = K3*H2
		fr = 2*W*H1
		fh = 2*H1*H2
		Za = n*D1
		Zb = Za*nc
		Zs = Zb*s
		Z1 = Zs*fr
		Gp2 = fr*fr
		Gp3 = fr*Gp2
		hp2 = fh*fh
		hp3 = fh*hp2
		# aK and nK, or −MK, are x and 2y of K·P over Z1; 7 and 5 are 6 ± 1
		a1 = xb*Gp2
		n1 = nb*Gp3
		a3 = b3*Gp2
		n3 = G3*Gp3
		a6 = Gp2*(D3 + b3)
		S7 = W*(N6 + nb)
		a7 = S7*S7 - a6 - a1
		d7 = a7 - a1
		n7 = 2*S7*d7 - n1
		S5 = W*(nb - N6)
		a5 = S5*S5 - a6 - a1
		d5 = a1 - a5
		n5 = 2*S5*d5 + n1
		# 60 and 36 are 48 ± 12
		a24 = b24*hp2
		n24 = G24*hp3
		a48 = hp2*(D24 + b24)
		M48 = N48*hp3
		a12 = x12b*hp2
		M12 = N12b*hp3
		S60 = H1*(N12b - N48)
		a60 = S60*S60 - a48 - a12
		d60 = a12 - a60
		n60 = 2*S60*d60 + M12
		S36 = H1*(N48 + N12b)
		a36 = S36*S36 - a48 - a12
		d36 = a36 - a12
		n36 = 2*S36*d36 - M12
		# the first and last difference of x among the pairs below
		p0 = a24 - a1
		s13 = a48 - a7`
	line := func(format string, args ...any) { t += "\n" + fmt.Sprintf(format, args...) }
	pairs := [][2]int{{24, 1}, {48, 1}, {12, 1}, {36, 1}, {60, 1}, {24, 3}, {48, 3}, {12, 3}, {36, 3}, {60, 3},
		{24, 5}, {48, 5}, {24, 7}, {48, 7}}
	// l is the product of all differences of x but one, from the products p before it and s behind it: f/2H for f = fe.
	for i := 1; i < 13; i++ {
		line("p%d = p%d*(a%d - a%d)", i, i-1, pairs[i][0], pairs[i][1])
	}
	line("p13 = p12*s13")
	for i := 12; i > 0; i-- {
		line("l%d = p%d*s%d", i, i-1, i+1)
		line("s%d = s%d*(a%d - a%d)", i, i+1, pairs[i][0], pairs[i][1])
	}
	line("fe = 2*p13\nF0 = Z1*fe\nA = F0*F0\nWe = fe*fe\nTe = p13*We")
	for _, o := range []int{1, 3, 5, 7} {
		line("x%d = a%[1]d*We\ny%[1]d = n%[1]d*Te", o)
	}
	for _, pair := range pairs[:5] {
		line("c%d = a%[1]d*We", pair[0])
	}
	for i, pair := range pairs { // the sum S and the difference D of centre C and offset O, with slopes t up to sign
		text := "tS = lI*(nC - nO)\nxS = tS*tS - cC - xO\nyS = tS*(xO - xS) - yO\ntD = lI*(nC + nO)"
		if pair[0] == 12 || pair[0] == 48 {
			text = "tS = lI*(MC + nO)\nxS = tS*tS - cC - xO\nyS = tS*(xS - xO) - yO\ntD = lI*(nO - MC)"
		}
		l := map[int]string{0: "s1", 13: "p12"}[i]
		if l == "" {
			l = fmt.Sprint("l", i)
		}
		line("%s", strings.NewReplacer("lI", l, "C", fmt.Sprint(pair[0]), "O", fmt.Sprint(pair[1]), "S", fmt.Sprint(pair[0]+pair[1]),
			"D", fmt.Sprint(pair[0]-pair[1])).Replace(text+"\nxD = tD*tD - cC - xO\nyD = tD*(xO - xD) + yO"))
	}
	return t
}

// The frame, in bytes from {mem}. The three stages share the room below the kept values:
//
//	table    places for values wherever there is room | spills of leaves | entries, at the first rows
//	look-up  planes | rows
//	steps    state, room for factors and products | spills | rows
//	kept     F0, A, P, K, the addresses of R and of the table's next row of numbers
const (
	timesBelow, timesPlanes, timesSpills, timesRows = -1024, -512, 2560, 4096
	timesEntry, timesRow                            = 144, 160 // four vectors of x, four of y, limb 6 of both; a row also has the sign
	timesF0                                         = timesRows + 96*timesRow
	timesA, timesP                                  = timesF0 + placeBytes, timesF0 + 2*placeBytes
	timesK, timesR                                  = timesP + 224, timesP + 320
	timesFrame                                      = timesR + 16 - timesBelow
	timesText                                       = 36 << 10 // bytes of code behind the table, or less
)

// disjoint stops the generator unless the regions of a stage, each an offset and a size, and the kept ones lie apart.
func disjoint(regions ...[2]int) {
	regions = append(regions, [][2]int{{timesF0, placeBytes}, {timesA, placeBytes}, {timesP, 216}, {timesK, 88}, {timesR, 16}}...)
	slices.SortFunc(regions, func(a, b [2]int) int { return a[0] - b[0] })
	end := timesBelow
	for _, r := range append(regions, [2]int{timesBelow + timesFrame, 0}) {
		require(end <= r[0], "regions of the frame overlap")
		end = r[0] + r[1]
	}
}

// timesStored is the range of entries, F0 and A, for the code that writes them and for the code that reads them.
var timesStored = tightLimbs

func timesTable(f *file, pool *[][2]uint64) *turnRows {
	m := &sheet{pool: pool, named: map[string]*entry{}, rows: &turnRows{}}
	for _, room := range [][2]int{{timesBelow, 0}, {combScalar, timesRows}, {timesRows + 32*timesEntry, timesF0}} {
		m.places = append(m.places, steps(room[0], placeBytes, (room[1]-room[0])/placeBytes)...)
	}
	regions := [][2]int{{combSpills, combScalar - combSpills}, {timesRows, 32 * timesEntry}}
	for _, at := range m.places {
		regions = append(regions, [2]int{at, placeBytes})
	}
	disjoint(regions...)
	m.until = slices.Repeat([]int{-1}, 2*len(m.places))
	m.until[0], m.until[1] = never, never
	h := newHybrid(pool)
	for k, name := range []string{"x0", "y", "scale"} { // from nine limbs of 58 bits in a row to five vectors, where entries come last
		x, p := &fiveVectors{r: [9]extent(slices.Repeat([]extent{unsigned(58)}, 9))}, h.op(pipeWord, false, extent{}, inFrame("x@", timesP+72*k))
		var v []*planned
		for n, i := range []int{1, 4, 7, 0, 6, 3} {
			v = append(v, &planned{vector: true})
			h.load(fmt.Sprintf("ldur %c@, [x@, #%d]", "qd"[n/3], 8*i), v[n:], nil, p)
		}
		p.address = true
		h.move("st", timesRows+80*k, []*planned{v[0], v[1], v[2], h.two("zip1", v[3], v[5]), v[4]}, fiveAt)
		m.named[name] = &entry{at: timesRows + 80*k, given: stored521(timesRows+80*k, x.r)}
	}
	h.plan.write(f)
	m.read(oddMultiples521())
	m.named["F0"].at, m.named["A"].at = timesF0, timesA
	for k := range 64 {
		name, at := fmt.Sprintf("%c%d", "xy"[k%2], k|1), timesRows+k/2*timesEntry
		kept := m.add(&entry{name: name, times: []int{1}, terms: []*entry{m.named[name]}})
		kept.at, kept.keep = at, func(_ *hybrid, x *fiveVectors) { limbsWithin(x.r, timesStored) }
	}
	f.op("movi v0.2d, #0") // the spare place, see write: zeros, though any words would do
	for k := range 9 {
		f.op("stp q0, q0, [{mem}, #%d]", m.places[0]+32*k)
	}
	m.write(f)
	runTurns(f)
	limbsWithin(m.named["F0"].limbs, timesStored)
	limbsWithin(m.named["A"].limbs, timesStored)
	return m.rows
}

// digits521 has for each of sixteen digits, which take twelve bytes of K, its two bytes, their shifts and its sign by i.
func digits521() (c [5][16]byte) {
	for j := range 16 {
		at := byte(6*j + 1)
		c[0][j], c[1][j], c[2][j], c[3][j], c[4][j] = at/8, at/8+1, -(at % 8), 8-at%8, byte(255*(1-j%2))
	}
	return c
}

// timesLookUp turns the table into planes: plane b has byte b of all entries. Then it reads all planes for sixteen digits
// at a time. A digit below zero has its index flipped, and the sign goes into the row as a mask. The top bytes of limbs are
// small, so words of them often have the form of an address (chapter 13): their planes are kept flipped. The steps store
// such words too often for Apple's cores all the same, and c/curve.c does not choose this routine there.
func timesLookUp(f *file, pool *[][2]uint64) {
	disjoint([2]int{timesPlanes, 32 * timesEntry}, [2]int{timesRows, 96 * timesRow})
	f.ops(inFrame("{row}", timesRows), inFrame("{table}", timesPlanes), "mov {left}, #9")
	flipped := func(b, r int) {
		if b%8 == 7 {
			f.op("not %s, %[1]s", v16(r))
		}
	}
	planes32(f, "Ltimes521_planes", timesEntry, flipped)
	f.op("address {pool}, Ltimes521_pool")
	for n, c := range digits521() {
		f.op("ldr q%d, [{pool}, #%d]", 18+n, 16*len(*pool))
		*pool = append(*pool, [2]uint64{binary.LittleEndian.Uint64(c[:]), binary.LittleEndian.Uint64(c[8:])})
	}
	f.ops("eor v22.16b, v22.16b, v26.16b", "movi v23.16b, #32", "movi v30.16b, #31",
		inFrame("{row}", timesRows), inFrame("{scalar}", timesK), "mov {groups}, #6")
	asm(f, `
	Ltimes521_digits:
		ldr q17, [{scalar}], #12
		tbl v16.16b, {v17.16b}, v18.16b
		tbl v17.16b, {v17.16b}, v19.16b
		ushl v16.16b, v16.16b, v20.16b
		ushl v17.16b, v17.16b, v21.16b
		orr v16.16b, v16.16b, v17.16b
		cmtst v17.16b, v16.16b, v23.16b
		not v17.16b, v17.16b
		eor v16.16b, v16.16b, v17.16b
		and v16.16b, v16.16b, v30.16b
		eor v17.16b, v17.16b, v22.16b`)
	for j := range 16 {
		f.ops(fmt.Sprintf("dup %s, v17.b[%d]", v16(j), j), fmt.Sprintf("str q%d, [{row}, #%d]", j, timesRow*j+timesEntry))
	}
	f.ops(inFrame("{table}", timesPlanes), "mov {left}, #9")
	lookUp32(f, "Ltimes521_piece", timesRow, flipped)
	f.ops(fmt.Sprintf("add {row}, {row}, #%d", 16*timesRow-timesEntry), "sub {groups}, {groups}, #1", "cbnz {groups}, Ltimes521_digits")
}

// timesState names what a step finds: the state, F0 and A, and the entry at {row}. It returns the end of the state.
func timesState(m *sheet) int {
	at, twice := timesBelow, tightLimbs
	for i := range twice {
		twice[i] = twice[i].up(1)
	}
	factor := func(name, uses string, limbs [9]extent) {
		x := &entry{name: name, carried: true, at: at, uses: uses, factor: dense(at, uses, limbs)}
		x.given = func(h *hybrid) *fiveVectors { // comes back from the words 8a, or 16a
			y := &fiveVectors{r: limbs}
			for n := range y.v {
				word, by := factorWords[n][0], 3
				if _, ok := x.factor.offset[word]; !ok {
					word, by = "d"+word[1:], 4
				}
				y.v[n] = h.vec(pipeShift, fmt.Sprintf("ushr v@.2d, v@.2d, #%d", by), h.vectors(x.at+x.factor.offset[word], 1)[0])
			}
			return y
		}
		m.named[name], at = x, at+8*len(x.factor.offset)
	}
	product := func(name string, a, b [9]extent, square bool) { // of factors in these ranges
		x := m.add(&entry{a: &entry{factor: &inMemory{limbs: a}}, b: &entry{factor: &inMemory{limbs: b}}, left: true})
		if square {
			x.b = x.a
		}
		m.named[name], x.at, at = x, at, at+x.bytes()
	}
	factor("U", "r", twice)
	factor("V", "l", tightLimbs)
	factor("X", "l", tightLimbs)
	factor("N", "sr", tightLimbs)
	product("g", tightLimbs, tightLimbs, true)
	product("z", tightLimbs, twice, false)
	open := opened(tightLimbs, tightLimbs, blockLows)
	m.named["F"] = &entry{at: at, limbs: open, given: stored521(at, open)}
	m.named["A"], m.named["F0"] = &entry{given: stored521(timesA, timesStored)}, &entry{factor: laidOut(timesF0, "r", 80, timesStored)}
	for y, name := range []string{"x0", "y0"} {
		m.named[name] = &entry{given: func(h *hybrid) *fiveVectors { return timesEntryAt(h, y) }}
	}
	return at + 80
}

// timesEntryAt loads x, or else y, which becomes 2p − y under the mask.
func timesEntryAt(h *hybrid, y int) *fiveVectors {
	load := func(r string, at int) *planned {
		x := &planned{vector: true}
		h.load(fmt.Sprintf("ldr %s@, [{row}, #%d]", r, at), []*planned{x}, nil)
		return x
	}
	x := &fiveVectors{[5]*planned{load("q", 64*y), load("q", 64*y+16), load("q", 64*y+32), load("q", 64*y+48), load("d", 128+8*y)}, timesStored}
	if y == 0 {
		return x
	}
	minus, mask := h.sum([]int{-1}, []*fiveVectors{x}, nothingLater), load("q", timesEntry)
	for n := range x.v {
		x.v[n] = h.change(pipeVector, extent{}, "bit v@.16b, v@.16b, v@.16b", x.v[n], minus.v[n], mask)
	}
	for i := range x.r {
		x.r[i] = x.r[i].or(minus.r[i])
	}
	return x
}

// timesStep writes a formula. What it names like a part of the state takes that place, and has to keep within its range.
// Xr, Yr and Zr go to the result at {row}.
func timesStep(f *file, pool *[][2]uint64, text string) {
	m := &sheet{named: map[string]*entry{}}
	end := timesState(m)
	disjoint([2]int{timesBelow, timesSpills - timesBelow}, [2]int{timesSpills, timesRows - timesSpills}, [2]int{timesRows, 96 * timesRow})
	old := maps.Clone(m.named)
	require(!strings.Contains(text, "between:"), "straight text has no turns")
	m.read(text)
	anew := slices.DeleteFunc(strings.Fields("U V X N g z F"), func(n string) bool { return m.named[n] == old[n] })
	for _, n := range anew {
		m.named[n].at, m.named[n].uses = old[n].at, old[n].uses
	}
	if x := m.named["F"]; x != old["F"] {
		x.keep = func(h *hybrid, y *fiveVectors) { h.move("st", x.at, y.v[:], fiveAt) }
	}
	for i, n := range []string{"Xr", "Yr", "Zr"} {
		if x := m.named[n]; x != nil {
			x.keep = func(h *hybrid, x *fiveVectors) { h.result(x, i) }
		}
	}
	h := newHybrid(pool)
	delete(h.outside, 26)
	h.near = map[int]string{timesBelow: "sp", 0: "{mem}", 1024: "{far}"}
	h.from, h.to = timesSpills, timesRows
	h.pace, h.forward = pace{6, 3, 48, 24, 8, 6}, 8 // by timing on Neoverse N3 and Apple M4
	m.straight(h, end, h.from)
	h.plan.write(f)
	for _, n := range anew {
		if x, was := m.named[n], old[n]; x.a != nil {
			require((x.a == x.b) == (was.a == was.b), "a square and a product differ in layout")
			limbsWithin(x.a.factor.limbs, was.a.factor.limbs)
			limbsWithin(x.b.factor.limbs, was.b.factor.limbs)
		} else if was.factor != nil {
			limbsWithin(x.limbs, was.factor.limbs)
		} else {
			limbsWithin(x.limbs, was.limbs)
		}
	}
}

// timesOne sets z to 1. Of the six blocks of a product, the fourth adds to the columns 0 to 2, and its fifth word is the
// low word of column 0, times 64.
func timesOne(f *file) {
	m := &sheet{named: map[string]*entry{}}
	timesState(m)
	z := m.named["z"]
	f.op("movi v0.2d, #0")
	for at := 0; at < z.bytes(); at += 32 {
		f.op("stp q0, q0, [{mem}, #%d]", z.at+at)
	}
	f.ops("mov {left}, #64", fmt.Sprintf("stur {left}, [{mem}, #%d]", z.at+3*48+4*8))
}

func times521A64(f *file) {
	const name = "Lfastp521_core_mul_a64_v2"
	unit(f, "row=x0 left=x1 pool=x27 table=x4 scalar=x6 groups=x7 flip=x5 index=v16",
		"R = [k]P for 1 ≤ k ≤ n − 1 and P on the curve, as f(R, k, P): Jacobian with Z not zero, in limbs of 58 bits.")
	n := elliptic.P521().Params().N.Bits()
	pool := inPairs(n)
	require((n[0]-64)%128 > 63, "the argument is for another order")
	f.line("\t.p2align 6\n%s:", name)
	openFrame(f, name, timesFrame)
	f.ops(fmt.Sprintf("add {mem}, sp, #%d", -timesBelow), fmt.Sprintf("str x0, [{mem}, #%d]", timesR), "address {pool}, Ltimes521_pool")
	k := xs(8, 9)
	oddScalar(f, k, "{pool}")
	point(f, "{scalar}", timesK)
	f.op("orr %s, %[1]s, #0x400", k[8])
	words(f, "st", append(k, "xzr", "{flip}"), "{scalar}", 0) // the last word has all ones if K is n − k
	point(f, "{table}", timesP)
	for at := 0; at < 216; at += 72 {
		words(f, "ld", k, "x2", at)
		words(f, "st", k, "{table}", at)
	}
	constants := func() {
		for k, c := range steady {
			if !slices.Contains(pool, c) {
				pool = append(pool, c)
			}
			f.op("ldr q%d, [{pool}, #%d]", 27+k, 16*slices.Index(pool, c))
		}
	}
	constants()
	rows := timesTable(f, &pool)
	f.ops(inFrame("{scalar}", timesK+80), "ld1r {v26.16b}, [{scalar}]")
	timesLookUp(f, &pool)
	f.let("pool", "x3", "far", "x27")
	f.ops("address {pool}, Ltimes521_pool", "add {far}, {mem}, #1024", inFrame("{row}", timesRows+86*timesRow))
	constants()
	timesStep(f, &pool, tangentStart)
	timesOne(f)
	f.line("Ltimes521_window:")
	f.ops(fmt.Sprintf("sub {row}, {row}, #%d", timesRow), "mov {left}, #5")
	f.line("\t.p2align 5\nLtimes521_double:")
	timesStep(f, &pool, tangentDouble)
	f.ops("sub {left}, {left}, #1", "cbnz {left}, Ltimes521_double")
	timesStep(f, &pool, tangentDoubleAdd)
	f.ops("sub {left}, {row}, {mem}", fmt.Sprintf("sub {left}, {left}, #%d, lsl #12", timesRows>>12), "cbnz {left}, Ltimes521_window",
		fmt.Sprintf("ldr {row}, [{mem}, #%d]", timesR))
	timesStep(f, &pool, tangentEnd)
	_, behind, _ := strings.Cut(f.String(), "Ltimes521_planes:")
	require(4*len(regexp.MustCompile("\n\t[a-z]").FindAllString(behind, -1)) >= timesText, "requests pass the end of the text")
	f.line("Ltimes521_end:")
	closeFrame(f, timesFrame)
	f.line("\trodata\n\t.p2align 6\nLtimes521_pool:")
	writePool(f, pool)
	f.line("Ltimes521_rows:")
	f.note("remarks: the product of the call; the earlier product that it adds up; the sum that it carries")
	rows.write(f)
	f.line("\t.text")
}
