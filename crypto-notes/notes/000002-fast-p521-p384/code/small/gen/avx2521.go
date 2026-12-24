package main

import (
	"math/big"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// P-521 has 18 limbs of 29 bits: t = 2^29, and t^18 = 2 modulo p. Limbs are centred on zero, and the product has room
// for no more than that, so the loops carry a factor that is a sum (tight).
var avx2521 = avx2Field{name: "avx2521", planes: planes521, last: 1, tight: true,
	form:  "An element has 18 limbs of 29 bits, centred on zero.",
	fresh: interval{-unit521, unit521}, loose: interval{-unit521, unit521},
	set: set521v, get: get521v, product: product521v, again: again521v, square: square521v, carry: carry521v}

const planes521, mask29, centre29, unit521 = 9, 1<<29 - 1, 1 << 28, 1<<28 + 1<<8

// Each column starts from start521v, and these add up to 2^34·(t^18 − 1), which is 2^34 modulo p. The centre is taken
// off again after the carries.
const start521v = mask29<<34 + centre29

// set521v cuts the number into limbs, and the carry centres them.
func set521v(v avx2Field, f *file) {
	for j := range planes521 {
		for half, r := range []Op{xmm(j), X10} {
			bit := 29 * (j + half*planes521)
			f.VMOVQ(byteAt(bit/8, RSI), r)
			f.VPSLLQ(imm8(64-29-bit%8), r, r)
			f.VPSRLQ(imm8(64-29), r, r)
		}
		f.VPUNPCKLDQ(X10, xmm(j), xmm(j))
	}
	carry521v(f)
	for j := range planes521 {
		f.VMOVQ(xmm(j), plane(RDI, j))
	}
	f.RET()
}

// get521v adds up the limbs of x + 2p, writing bytes as they are finished. It then folds what lies above bit
// 521 and reduces. The number is below 7·2^521, so the fold leaves less than 2p.
func get521v(v avx2Field, f *file) {
	sum, limb, twoP := X0, X1, X2
	f.VPXOR(sum, sum, sum)
	f.VMOVDQU(Y0, byteAt(40, RDI))
	f.remark("clears bytes 40 to 71")
	f.note("limbs plus those of 2p, so that none is negative; each store but the last is overwritten above its finished bytes")
	number := between(0, 0)
	for k := range 2 * planes521 {
		bit, bias := 29*k, uint64(mask29-oneIf(k == 0))
		number = number.plus(v.biased(k, bias).up(bit))
		f.VMOVD(v.limbAt(RSI, k), limb)
		f.VMOVQ(word(bias), twoP)
		f.VPADDD(twoP, limb, limb)
		f.VPSLLQ(imm8(bit%8), limb, limb)
		f.VPADDQ(limb, sum, sum)
		f.VMOVQ(sum, byteAt(bit/8, RDI))
		f.VPSRLQ(imm8(((bit+29)/8-bit/8)*8), sum, sum)
	}
	require(number.hi.Cmp(new(big.Int).Lsh(big.NewInt(7), 521)) < 0, "an element may reach 7·2^521")
	f.note("the bits from 521 on come back at bit 0")
	f.VMOVQ(at(8, RDI), limb) // slots of secrets lie within a prefetcher's reach (x86.go)
	f.VMOVQ(limb, RAX)
	f.ANDQ(I32(511), at(8, RDI))
	f.SHRQ(imm8(9), RAX)
	f.ADDQ(RAX, ptr(RDI))
	for i := 1; i < 9; i++ {
		f.ADCQ(imm8(0), at(i, RDI))
	}
	f.MOVQ(RDI, RSI)
	f.MOVQ(R14, RDX)
	f.remark("p is the first slot")
	f.JMP(unitAt("reduce"))
}

// The constants of a carry stay in registers.
var masks521v, centres521v, wrap521v = Y15, Y14, Y13

func constants521v(f *file) {
	f.VPBROADCASTQ(word(mask29<<32|mask29), masks521v)
	f.VPBROADCASTQ(word(centre29<<32|centre29), centres521v)
	f.VPBROADCASTQ(word(0<<32|1), wrap521v)
}

// cut521v leaves the carries of the plane in r in out, and adds those in in, if there are any.
func cut521v(f *file, r, in, out Op) {
	f.VPADDD(centres521v, r, r)
	f.VPSRAD(imm8(29), r, out)
	f.VPAND(masks521v, r, r)
	f.VPSUBD(centres521v, r, r)
	if in != nil {
		f.VPADDD(in, r, r)
	}
}

// round521v turns the carries of the last plane into those for the first: limb 8 carries into limb 9, and limb 17 twice
// into limb 0.
func round521v(f *file, r Op) {
	f.VPSHUFD(U8(swapHalves), r, r)
	f.VPSLLVD(wrap521v, r, r)
}

// carry521v carries each limb into the next.
func carry521v(f *file) {
	constants521v(f)
	in, out := Op(nil), Op(Y10)
	for j := range planes521 {
		cut521v(f, y(j), in, out)
		in, out = out, map[Op]Op{Y10: Y11, Y11: Y10}[out]
	}
	round521v(f, in)
	f.VPADDD(in, Y0, Y0)
}

// The scratch of a product has 32-byte vectors: the planes of b, then the columns.
var planeOfB = func(j int) spot { return scratchSpot(j, "b[%d] b[%d]", j, j+planes521) }

func sumAt(third, m int, name string) spot {
	return scratchSpot(planes521+third+3*m, "%s[%d]", name, m)
}

// product521v makes ab. An element is A0 + t·A1 + t²·A2, where the third Ai has the limbs i, i + 3, .. as a number
// in z = t³, and z⁶ = 2. With Pi = Ai·Bi and Pij = (Ai − Aj)·(Bj − Bi), the thirds of the product are
// C0 = P0 + z·(P1 + P2 + P12), C1 = P0 + P1 + z·P2 + P01 and C2 = P0 + P1 + P2 + P02 (chapter 10).
func product521v(f *file) {
	factors(f, RDX, planes521, 0)
	for j := range planes521 {
		planeOfB(j).store(f, y(j))
	}
	f.label("vector")
	f.timed("avx2521product", []int{}, func() { thirds521v(f, six521v, false) })
	f.label("carries")
	f.timed("avx2521columns", registersFrom(0, planes521), func() { columns521v(f) })
}

// square521v makes a² from six squares. Those of differences are taken off.
func square521v(f *file) {
	f.timed("avx2521square", []int{}, func() {
		thirds521v(f, func(f *file, i, j int) { sixSquared521v(f, i, j, nil) }, true)
	})
}

// thirds521v makes the columns from the six small products.
func thirds521v(f *file, six521v func(f *file, i, j int), square bool) {
	row := func(m int) Op { return y(6 + m) }
	// up adds z times the rows to the sums at from, and stores them to those at to. It keeps the rows.
	up := func(from, to int, fromName, toName string) {
		for m := range 6 {
			x := row((m + 5) % 6)
			if m == 0 {
				f.VPADDQ(x, x, Y0)
				x = Y0
			}
			sumAt(from, m, fromName).add(f, x, Y0)
			sumAt(to, m, toName).store(f, Y0)
		}
	}
	six521v(f, 1, 1)
	for m := range 6 {
		sumAt(1, m, "P1").store(f, row(m))
	}
	six521v(f, 0, 0)
	f.VPBROADCASTQ(word(start521v), Y0)
	f.remark("goes into each column once")
	for m := range 6 {
		f.VPADDQ(Y0, row(m), row(m))
		sumAt(0, m, "P0").store(f, row(m))
		sumAt(1, m, "P1").add(f, row(m), row(m))
		sumAt(2, m, "P0 + P1").store(f, row(m))
	}
	six521v(f, 2, 2)
	for m := range 6 {
		sumAt(1, m, "P1").add(f, row(m), y(m))
	}
	for m := range 6 { // as up, on P1 + P2
		x := y((m + 5) % 6)
		if m == 0 {
			f.VPADDQ(x, x, x)
		}
		sumAt(0, m, "P0").add(f, x, x)
		sumAt(0, m, "C0").store(f, x)
	}
	up(2, 1, "P0 + P1", "C1")
	for m := range 6 {
		sumAt(2, m, "P0 + P1").add(f, row(m), row(m))
		sumAt(2, m, "C2").store(f, row(m))
	}
	if square {
		sixSquared521v(f, 1, 2, func(m int) (spot, bool) { return sumAt(0, (m+1)%6, "C0"), m < 5 })
		f.VPADDQ(row(5), row(5), row(5))
		sumAt(0, 0, "C0").load(f, Y0)
		f.VPSUBQ(row(5), Y0, row(5))
		for m := range 6 {
			sumAt(0, (m+1)%6, "C0").store(f, row(m))
		}
		for third := 1; third < 3; third++ {
			sixSquared521v(f, 0, third, func(m int) (spot, bool) { return sumAt(third, m, "C"), true })
			for m := range 6 {
				sumAt(third, m, "C").store(f, row(m))
			}
		}
		return
	}
	six521v(f, 1, 2)
	up(0, 0, "C0", "C0")
	for third := 1; third < 3; third++ {
		six521v(f, 0, third)
		for m := range 6 {
			sumAt(third, m, "C").add(f, row(m), row(m))
			sumAt(third, m, "C").store(f, row(m))
		}
	}
}

// sixSquared521v leaves the square of Ai or Ai − Aj in Y6 to Y11, from 21 products of its limbs x and their doubles
// d. A row for which from has a sum takes the products off it.
func sixSquared521v(f *file, i, j int, from func(m int) (spot, bool)) {
	f.note("the square of the thirds %s", listed([]int{i, j}[:1+oneIf(i != j)]))
	x, d, t := []Op{Y0, Y1, Y2, Y3, Y4, Y5}, []Op{Y12, Y13, Y14, Y0, Y1, Y2}, Y15
	for g := range 3 {
		f.VMOVDQU(plane(RSI, 3*g+i), x[g])
		if i != j {
			f.VPSUBD(plane(RSI, 3*g+j), x[g], x[g])
		}
		f.VMOVSHDUP(x[g], x[3+g])
		f.VPADDD(x[g], x[g], d[g])
	}
	var begun, minus [6]bool
	for m := range 6 {
		if from == nil {
			break
		}
		if sum, found := from(m); found {
			sum.load(f, y(6+m))
			begun[m], minus[m] = true, true
		}
	}
	for late := range 2 { // first the products without d3 to d5, which take the places of x0 to x2
		for g := 3; g < 6 && late == 1; g++ {
			f.VPADDD(x[g], x[g], d[g])
		}
		for k := range 36 {
			a, b := k/6, k%6
			wraps, m := a+b >= 6, (a+b)%6
			if a > b || oneIf(wraps) != late {
				continue
			}
			u, v := map[bool]Op{true: x[a], false: d[a]}[a == b], map[bool]Op{true: d[b], false: x[b]}[wraps]
			switch row := y(6 + m); {
			case !begun[m]:
				f.VPMULDQ(u, v, row)
				begun[m] = true
			case minus[m]:
				f.VPMULDQ(u, v, t)
				f.VPSUBQ(t, row, row)
			default:
				f.VPMULDQ(u, v, t)
				f.VPADDQ(t, row, row)
			}
		}
	}
}

// again521v keeps the planes of b for MULBY, and sends SQR back.
func again521v(f *file) {
	f.TESTQ(RBX, RBX)
	f.JEQ(f.to("vector"))
	f.CMPQ(RBX, imm8(1))
	f.JEQ(unitAt("avx2521sqr"))
}

// six521v leaves Pi or Pij in Y6 to Y11. Its columns are the Toeplitz matrix with the diagonals d(l) = y[l] for l ≥ 0
// and 2y[6 + l] below, times the vector v of the first factor. A cut splits the matrix into the blocks T(0) on its
// diagonal, T(−) above and T(+) below, and the vector into halves v0 and v1. With s = T(0)·(v0 + v1), the low rows are
// s + (T(−) − T(0))·v1 and the high rows s + (T(+) − T(0))·v0. A plane has (L, H) = (y[g], y[g + 3]). With F = H − L
// and E = 2H − L, the diagonals −2 to 2 are
//
//	T(0)           2H1  2H2  L0 L1 L2
//	T(+) − T(0)    −E1  −E2  F0 F1 F2
//	T(−) − T(0)   −2F1 −2F2  E0 E1 E2
func six521v(f *file, i, j int) {
	name := listed([]int{i, j}[:1+oneIf(i != j)])
	f.note("P of the thirds %s", name)
	L, v, low, high, H, t := 0, 3, 6, 9, []Op{Y14, Y12, Y13}, Y15
	for g := range 3 {
		planeOfB(3*g+j).load(f, y(L+g))
		f.VMOVDQU(plane(RSI, 3*g+i), y(v+g))
		if i != j {
			f.VPSUBD(planeOfB(3*g+i).Mem, y(L+g), y(L+g))
			f.VPSUBD(plane(RSI, 3*g+j), y(v+g), y(v+g))
		}
	}
	// block adds the products of diagonal l with the vector at x to the rows, or takes them off.
	block := func(l int, d Op, x, rows int, add func(...Op)) {
		for k := max(0, -l); k < min(3, 3-l); k++ {
			f.VPMULDQ(d, y(x+k), t)
			add(t, y(rows+l+k), y(rows+l+k))
		}
	}
	f.note("s, with v0 + v1 where the high rows will be")
	for g := range 3 {
		f.VMOVSHDUP(y(v+g), y(high+g))
		f.VPADDD(y(v+g), y(high+g), y(high+g))
		f.VPMULDQ(y(L), y(high+g), y(low+g))
	}
	for g := 1; g < 3; g++ {
		block(g, y(L+g), high, low, f.VPADDQ)
		f.VMOVSHDUP(y(L+g), H[g])
		f.VPADDD(H[g], H[g], H[0])
		block(g-3, H[0], high, low, f.VPADDQ)
	}
	f.note("F in the place of L, E in that of H")
	f.VMOVSHDUP(y(L), H[0])
	F, E := L, H
	for g := range 3 {
		f.VPSUBD(y(L+g), H[g], y(F+g))
		f.VPADDD(y(F+g), H[g], E[g])
	}
	f.note("the high rows")
	for g := range 3 {
		f.VPMULDQ(y(F), y(v+g), y(high+g))
		f.VPADDQ(y(low+g), y(high+g), y(high+g))
	}
	for g := 1; g < 3; g++ {
		block(g, y(F+g), v, high, f.VPADDQ)
		block(g-3, E[g], v, high, f.VPSUBQ)
	}
	f.note("the low rows")
	for g := range 3 {
		f.VMOVSHDUP(y(v+g), y(v+g))
	}
	for g := range 3 {
		block(g, E[g], v, low, f.VPADDQ)
	}
	for g := 1; g < 3; g++ { // twice F could leave 32 bits
		f.VPADDD(y(v+g), y(v+g), y(v+g))
	}
	for g := 1; g < 3; g++ {
		block(g-3, y(F+g), v, low, f.VPSUBQ)
	}
}

// columns521v turns the columns into planes, in two chains of carries. Columns 8 and 17 carry first, each into the
// other chain, so that only small carries are left at the ends.
func columns521v(f *file) {
	toLow, toHigh, last, top, high, masks, centres := Y10, Y11, Y12, Y13, Y14, Y15, Y9
	column := func(k int) spot { return scratchSpot(planes521+k, "c[%d]", k) }
	column(8).load(f, last)
	column(17).load(f, top)
	f.VPSRLQ(imm8(29), top, toLow)
	f.VPADDQ(toLow, toLow, toLow)
	f.VPBROADCASTQ(word(1<<34), high)
	f.VPSUBQ(high, toLow, toLow)
	f.remark("what the starts add up to")
	f.VPSRLQ(imm8(29), last, toHigh)
	keepLow(f, 29, last)
	keepLow(f, 29, top)
	f.VPBROADCASTQ(word(mask29<<32|mask29), masks)
	f.VPBROADCASTQ(word(centre29<<32|centre29), centres)
	for j := range planes521 {
		if j < planes521-1 {
			column(j).add(f, toLow, y(j))
			column(planes521+j).add(f, toHigh, high)
		} else {
			f.note("the chains end in limbs 8 and 17, which carry into 9 and, twice, into 0 (Y0)")
			f.VPADDQ(last, toLow, y(j))
			f.VPADDQ(top, toHigh, high)
		}
		f.VPSRLQ(imm8(29), y(j), toLow)
		f.VPSRLQ(imm8(29), high, toHigh)
		packHalves(f, high, y(j))
		f.VPAND(masks, y(j), y(j))
		f.VPSUBD(centres, y(j), y(j))
	}
	f.VPADDD(toHigh, Y0, Y0)
	f.VPADDD(toHigh, Y0, Y0)
	f.VPSLLQ(imm8(32), toLow, toLow)
	f.VPADDD(toLow, Y0, Y0)
}
