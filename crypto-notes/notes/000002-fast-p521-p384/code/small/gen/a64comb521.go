package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
)

// [k]G on P-521 for AArch64, by a comb of four tables (chapter 5) whose doubling is two sums (chapter 3).
//
// Digits are those of a64comb.go, for i < 528. The point of set s in a column is e_s. R begins as e_0 + e_3 of column 15,
// and each column below gives R ← U + V = 2R + e_0 + e_1 + e_2 + e_3 with U = R + (e_0 + e_1), V = R + (e_2 + e_3).
//
// No addition meets equal or opposite points. All are multiples of G, so the sum and the difference of two multiples
// have to lie between −n and n, and not be zero. An entry is below 2^513 in size. R is (K − lower columns)/2^(j+1), and so
// below n/2 + 2^513: all sums and differences are below n, but for the last U + V, which is K. They are not zero:
//   - e_0 ± e_1, e_2 ± e_3 and e_0 ± e_3 have their lowest power of two once;
//   - R is odd by set 3 alone, so R ± (e_0 + e_1), U + V and U − V = e_0 + e_1 − e_2 − e_3 are odd;
//   - the top teeth of set 0 give R an odd multiple of 2^512, and all else in R ± (e_2 + e_3) is below 2^512.
//
// The proofs have the model in Models/P521A64/BaseRules.lean, and this check and the routine's theorem in
// Routines/A64/Base521/Main.lean.

// (X, N) over D stands for the point (X/D², N/2D³). Two points over D with h = X0 − X1 have the slope u/2hD for
// u = N0 − N1. With q = 4h² and w = q·(X0 + X1), their sum is (u² − w, u·(2u² − 3w) + q·h·(N0 + N1)) over −2hD.
//
// The state is U = (XV + H, NU) and V = (XV, NV) over one D, and FH = H·D, not yet added up. With d0 and d1 the
// differences of x in the two pairs of the next column and F = 2·FH·d0·d1, column521 gives R = U + V = (X, N) over −F,
// the sums of the pairs (X + h0, NA) and (X + h1, NB) over −F, and the next U and V over 2·h0·h1·F. last521 gives U + V
// as (X/Z², Y/Z³). In the catalogue these are column-4-prepared-31m8s, begun at its last sum, and add-coz-last-5m2s.
// Each of the five sums is the rule above with u, h and D multiplied through by the other pairs' differences.
const column521 = `
	Z = 2*FH
	between: d0 = x0 - x1
	d1 ~ x2 - x3
	dd = d0*d1
	k = H*dd
	between: k2 = 2*k
	q = k2*k2
	u = dd*(NU - NV)
	w = q*(H + 2*XV)
	uu := u*u
	X = uu - w
	qk = q*k
	a = 2*uu - 3*w
	N = u*a + qk*(NU + NV)

	L0 = Z*d1
	L1 = Z*d0
	F = L0*d0
	PP = F*F
	PPP = PP*F
	c0 = L0*(y0 - y1)
	w0 = PP*(x0 + x1)
	s0 := c0*c0
	h0 = s0 - w0 - X
	a0 = 2*s0 - 3*w0
	NA = c0*a0 + PPP*(y0 + y1)
	c1 = L1*(y2 - y3)
	w1 = PP*(x2 + x3)
	s1 := c1*c1
	h1 = s1 - w1 - X
	a1 = 2*s1 - 3*w1
	NB = c1*a1 + PPP*(y2 + y3)

	e = h0*h1
	between: e2 = 2*e
	W = e2*e2
	T = W*e
	m0 = h1*(NA - N)
	v0 = W*(h0 + 2*X)
	m1 = h0*(NB - N)
	v1 = W*(h1 + 2*X)
	s3 := m1*m1
	XV = s3 - v1
	s2 := m0*m0
	H = s2 - v0 - XV
	a2 = 2*s2 - 3*v0
	a3 = 2*s3 - 3*v1
	NU = m0*a2 + T*(NA + N)
	NV = m1*a3 + T*(NB + N)
	Fe = e2*F
	FH := Fe*H`

// D gives the constant a place in the frame, from which a product reads its factors.
const first521 = `
	between: H = x0 - x3
	between: XV = x3
	between: NU = 2*y0
	between: NV = 2*y3
	D ~ one
	FH := H*D`

const last521 = `
	Z = 2*FH
	between: H2 = 2*H
	A = H2*H2
	between: c = NU - NV
	b0 = A*(H + XV)
	b1 = A*XV
	X = c*c - b0 - b1
	o = NV*(b1 - b0)
	Y = c*(b1 - X) + o`

// The frame, from {mem}: spills from 80 on; K; places, also below {mem}, first a spare one, the state and FH; for each
// column the rows of its four points.
const (
	combSpills, combScalar, combPlaces, combBelow, combPlaceCount = 80, 416, 512, 12 * placeBytes, 20
	combRows, combRow                                             = combPlaces + combPlaceCount*placeBytes - combBelow, 144
	combKept                                                      = combRows + 64*combRow
)

func placeAt(k int) int {
	return placeBytes*k - combBelow + combPlaces*oneIf(placeBytes*k >= combBelow)
}

var combState = []string{"H", "XV", "NU", "NV"}

// combStep writes a formula, from the state and the rows at {row} to the state or the result.
func combStep(f *file, pool *[][2]uint64, name, text string) {
	m := &sheet{name: name, pool: pool, named: map[string]*entry{}, shift: -1,
		reload: []string{fmt.Sprintf("ldr {row}, [{mem}, #%d]", combKept), "address {pool}, Lcomb521_pool"}}
	for k := range combPlaceCount {
		until := []int{-1, never}[oneIf(k < 6)]
		m.places, m.until = append(m.places, placeAt(k)), append(m.until, until, until)
	}
	for k, n := range combState {
		at := placeAt(1 + k)
		m.named[n] = &entry{name: n, carried: true, at: at, factor: laidOut(at, "slr", 80, tightLimbs), given: stored521(at, tightLimbs)}
	}
	for i := range 8 { // a row has four vectors of x, four of y, and limb 6 of both
		s, y := i/2, i%2
		m.named[fmt.Sprintf("%c%d", "xy"[y], s)] = &entry{given: func(h *hybrid) *fiveVectors {
			h.bases = map[int]string{-1: "{row}"}
			x, at := &fiveVectors{[5]*planned{{vector: true}, {vector: true}, {vector: true}, {vector: true}, {vector: true}}, above(0)}, combRow*s+64*y
			h.move("ld", -1, x.v[:4], []int{at, at + 16, at + 32, at + 48})
			h.load(fmt.Sprintf("ldr d@, [{row}, #%d]", combRow*s+128+8*y), x.v[4:], nil)
			return x
		}}
	}
	m.named["one"] = &entry{given: func(h *hybrid) *fiveVectors {
		x, zero := &fiveVectors{r: [9]extent(slices.Repeat([]extent{between(0, 1)}, 9))}, h.pair(0, 0)
		x.v = [5]*planned{zero, zero, zero, h.pair(1, 0), zero}
		return x
	}}
	product := opened(tightLimbs, tightLimbs, blockLows) // of two tight factors, for which H and XV stand in
	if text != first521 {
		m.named["FH"] = m.add(&entry{name: "FH", a: m.named["H"], b: m.named["XV"], left: true, limbs: product})
		m.named["FH"].at = placeAt(5)
	}
	old := maps.Clone(m.named)
	m.read(text)
	for _, n := range combState {
		if x := m.named[n]; x.given == nil {
			x.after, x.at, x.uses = old[n], old[n].at, "slr"
		}
	}
	if x := m.named["FH"]; !x.left {
		x.after, x.at, x.stays = old["FH"], placeAt(5), true
	}
	for i, n := range []string{"X", "Y", "Z"}[:3*oneIf(text == last521)] {
		m.add(&entry{name: n, times: []int{1}, terms: []*entry{m.named[n]}}).keep = func(h *hybrid, x *fiveVectors) {
			h.result(x, i)
		}
	}
	m.write(f)
	for _, n := range combState {
		limbsWithin(m.named[n].factor.limbs, tightLimbs)
	}
	limbsWithin(m.named["FH"].limbs, product)
}

// row521 is nine pairs of limbs, in the order of the vectors. −y has the 521 bits of y flipped.
func row521(x, y *big.Int) (bytes, negate []byte) {
	for piece := range 9 { // four vectors of x, four of y, and limb 6 of both
		var upper, upperOfY byte
		for half := range 2 {
			i, ofY := limbInLane[piece%4*2+half], piece/4
			if piece == 8 {
				i, ofY = 6, half
			}
			limb := new(big.Int).Rsh([]*big.Int{x, y}[ofY], uint(58*i)).Uint64() & mask58
			bytes = append(bytes, binary.LittleEndian.AppendUint64(nil, limb)[:7]...)
			all := byte(1<<(bitsOf521(i)-56) - 1)
			upper, upperOfY = upper|byte(limb>>56)<<(2*half), upperOfY|all*byte(ofY)<<(2*half)
			negate = append(negate, byte(255*ofY))
		}
		bytes, negate = append(bytes, upper), append(negate, upperOfY)
	}
	return bytes, negate
}

func comb521() *a64Comb {
	return &a64Comb{name: "comb521", curve: elliptic.P521(), sets: [4]combSet{{9, 16, 384}, {8, 15, 264}, {8, 15, 144}, {9, 16, 0}},
		row: row521, packed: true, pieces: 9, below: combBelow, scalar: combScalar, rows: combRows, kept: combKept}
}

// argued521 stops the generator unless the sets are as the argument at the top takes them.
func (c *a64Comb) argued521() {
	s := c.sets
	require(c.digits() == 528 && s[0].lowest+s[0].columns*(s[0].teeth-1) == 512 && s[3].lowest == 0 &&
		s[0].columns == 16 && s[1].columns == 15 && s[2].columns == 15 && s[3].columns == 16, "the argument is for another comb")
}

func base521A64(f *file) {
	const symbol = "Lfastp521_core_base_a64_v2_large"
	c := comb521()
	c.argued521()
	unit(f, combNames, "R = [k]G for 1 ≤ k ≤ n − 1, as f(R, k): Jacobian, in limbs of 58 bits.")
	c.enter(f, symbol)
	f.ops(inFrame("{row}", c.column(15)), "mov {left}, #15", c.keep("st"))
	for k, x := range steady {
		f.op("ldr q%d, [{pool}, #%d]", 27+k, 16*len(c.pool))
		c.pool = append(c.pool, x)
	}
	combStep(f, &c.pool, "first521", first521)
	f.op("%s", c.keep("ld"))
	f.line("\t.p2align 5\nLcomb521_column:")
	f.ops(fmt.Sprintf("sub {row}, {row}, #%d", 4*combRow), "sub {left}, {left}, #1", c.keep("st"))
	combStep(f, &c.pool, "column521", column521)
	f.ops(c.keep("ld"), "cbnz {left}, Lcomb521_column")
	f.ops(fmt.Sprintf("ldr {row}, [{mem}, #%d]", combKept+16), c.keep("st"))
	combStep(f, &c.pool, "last521", last521)
	f.op("b Lcomb521_end")
	c.leave(f, symbol, func() {
		f.line("\t.p2align 5\nLfastp521_core_mul_a64_v2_from:\n\t.cfi_startproc")
		for _, kinds := range strings.Fields("mm ms sm ss nm ns") {
			leaf(f, kinds[0], kinds[1])
		}
		f.line("\t.cfi_endproc\nLfastp521_core_mul_a64_v2_to:") // [k]P asks for the rest itself
	})
}
