package main

import (
	"crypto/elliptic"
	"maps"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// bits521 is the number of bits of limb i of a residue, and mask521 the address of its mask.
func bits521(i int) int {
	if i == 8 {
		return 57
	}
	return 58
}
func mask521(i int) Mem { return word(1<<bits521(i) - 1) }

// An element of P-521 is A0 + t·A1 + t²·A2 with t = 2^58. Third Ai has the limbs i, i + 3 and i + 6, in three lanes of
// a register, as a number in u = t³, where u³ = 2. General registers multiply; vectors add and carry (chapter 9).
// All nine limbs have 58 bits here, so that limbs of all ones are 2p + 1; only tables and GET cut the last to 57.
// Sums carry, and all units leave limbs of at most most521x. The fourth lane goes along, read by no other. It has
// what the scratch held, so words 3, 7 and 11 of an element count as secret; MOV and FILL copy them with the limbs.
const most521x = 1<<58 + 1<<7

// limb521 is the word of limb j.
func limb521(j int) int { return j%3*4 + j/3 }

// The constants of the units stay in registers: loads from the constants could wait for stores to the scratch whose
// addresses agree with theirs in the low 12 bits. bias0Y, biasY, biasY are the thirds of 16p, and firstY has upShifts.
var maskY, firstY, bias0Y, biasY = Y15, Y12, Y14, Y5

const biasShift = 3
const leastBias, mostBias = (mask58 - 1) << biasShift, mask58 << biasShift

var masks521x, bias0 = []uint64{mask58, mask58, mask58, 0}, []uint64{leastBias, mostBias, mostBias, 0}
var biases = []VecPhysical{bias0Y, biasY, biasY}

// thirdUp takes lane l from the lane in bits 2l and 2l + 1 of upOrder, and shifts it by upShifts[l].
var upOrder, upShifts = 0xd2, []uint64{1, 0, 0, 0}

func upFrom(lane int) int { return upOrder >> (2 * lane) & 3 }

// checkConstants521x stops the generator unless thirdUp multiplies by u, the bias is a multiple of p with limbs from
// leastBias to mostBias, and a carry, which is below 64, leaves limbs within most521x.
func checkConstants521x() {
	imm8(upOrder)
	sum := new(big.Int)
	for lane := range 3 {
		require((upFrom(lane)+1)%3 == lane && upShifts[lane] == uint64(upFrom(lane)+1)/3, "thirdUp")
		require(masks521x[lane]+63<<upShifts[lane] <= most521x, "carries")
		for third, r := range biases {
			limb := map[VecPhysical]uint64{bias0Y: bias0[lane], biasY: masks521x[lane] << biasShift}[r]
			require(leastBias <= limb && limb <= mostBias, "limbs of the bias")
			sum.Add(sum, new(big.Int).Lsh(new(big.Int).SetUint64(limb), uint(58*(third+3*lane))))
		}
	}
	require(sum.Mod(sum, elliptic.P521().Params().P).Sign() == 0, "the bias is a multiple of p")
}

// carriable stops the generator unless the bias, less minus and with plus, fits a word.
func carriable(minus, plus *big.Int, what string) {
	require(minus.Cmp(big.NewInt(leastBias)) <= 0, what+": the bias")
	require(new(big.Int).Add(plus, big.NewInt(mostBias)).BitLen() <= 64, what+": the sum")
}

func multiple(n int, x int64) *big.Int { return new(big.Int).Mul(big.NewInt(int64(n)), big.NewInt(x)) }

func constants521x(f *file) {
	checkConstants521x()
	f.note("masks, the shifts for u, and the thirds of 16p")
	f.VMOVDQU(word(masks521x...), maskY)
	f.VMOVDQU(word(upShifts...), firstY)
	f.VMOVDQU(word(bias0...), bias0Y)
	f.VPSLLQ(imm8(biasShift), maskY, biasY)
}

// thirdUp multiplies a third by u: its lanes move up, and the last comes round doubled.
func thirdUp(f *file, r Register, shifts Op) {
	f.VPERMQ(U8(upOrder), r, r)
	f.VPSLLVQ(shifts, r, r)
}

// plusBias adds 16p to the thirds in Y0 to Y2.
func plusBias(f *file) {
	for i, bias := range biases {
		f.VPADDQ(bias, y(i), y(i))
	}
}

// carryThirds carries each of the thirds in Y0 to Y2 into the next, and stores them at the register to.
func carryThirds(f *file, to Register) {
	carryInPlace(f, firstY)
	f.VMOVDQU(Y0, ptr(to))
	f.VMOVDQU(Y1, byteAt(32, to))
	f.VMOVDQU(Y2, byteAt(64, to))
}

func carryInPlace(f *file, shifts Op) {
	top, carry := Y3, Y4
	f.VPSRLQ(imm8(58), Y2, top)
	f.VPAND(maskY, Y2, Y2)
	f.VPSRLQ(imm8(58), Y1, carry)
	f.VPAND(maskY, Y1, Y1)
	f.VPADDQ(carry, Y2, Y2)
	f.VPSRLQ(imm8(58), Y0, carry)
	f.VPAND(maskY, Y0, Y0)
	f.VPADDQ(carry, Y1, Y1)
	thirdUp(f, top, shifts)
	f.VPADDQ(top, Y0, Y0)
}

// The six small products of Karatsuba's method, by the thirds that their factors sum. In this order each sum of
// gather521 begins with a plus.
var karatsuba = [...][]int{{0, 2}, {1, 2}, {0, 1}, {0}, {1}, {2}}

// small521 names small product k.
func small521(k int) string { return "P" + strings.ReplaceAll(listed(karatsuba[k]), " ", "") }

// The scratch, in words: factors and columns of the small products, then two pointers, and a count or the step
// of b in MUL. The words between are unused; check-gen pins the places.
const (
	leftAt     = 0
	rightAt    = leftAt + 4*len(karatsuba)
	columnsAt  = rightAt + 8*len(karatsuba)
	pointersAt = columnsAt + 8*len(karatsuba) + 8
	countAt    = pointersAt + 4
)

// A factor521 is a word in the scratch: limb i of the left or right factor of small product k, once or twice, moved up
// by three bits.
type factor521 struct{ at, k, i, times int }

const movedUp = (64 - 58) / 2

func left(k, i int) factor521   { return factor521{leftAt + 4*k + i, k, i, 1} }
func right(k, i int) factor521  { return factor521{rightAt + 8*k + 4 + i, k, i, 1} }
func double(k, i int) factor521 { return factor521{rightAt + 8*k + i, k, i, 2} }
func lowOf(k, i int) Mem        { return scratch(columnsAt + 8*k + i) }
func highOf(k, i int) Mem       { return scratch(columnsAt + 8*k + 4 + i) }

func (x factor521) most() *big.Int {
	return multiple(x.times*len(karatsuba[x.k])<<movedUp, most521x)
}

// eightfold writes 8 times the thirds at base and their sums, and 16 times them if twice is given.
func eightfold(f *file, base Register, once, twice func(k, i int) factor521) {
	f.note("factors from the element at %s, times 8%s", base.Asm(), map[bool]string{true: ", also doubled"}[twice != nil])
	for i := range 3 {
		f.VMOVDQU(byteAt(32*i, base), y(i))
		f.VPSLLQ(imm8(movedUp), y(i), y(i))
	}
	factors521(f, 0, Y3, once, twice, func(x factor521) Mem { return scratch(x.at) })
}

// factors521 writes them from the thirds, times 8, in three registers from number first on.
func factors521(f *file, first int, spare Op, once, twice func(k, i int) factor521, at func(factor521) Mem) {
	for k, thirds := range karatsuba {
		r := Op(y(first + thirds[0]))
		if len(thirds) == 2 {
			r = spare
			f.VPADDQ(y(first+thirds[0]), y(first+thirds[1]), r)
		}
		f.VMOVDQU(r, at(once(k, 0)))
		if twice != nil {
			f.VPADDQ(r, r, spare)
			f.VMOVDQU(spare, at(twice(k, 0)))
		}
	}
}

// A term521 adds the product of two words to a column.
type term521 struct {
	column int
	x, y   factor521
}

// cubic says how often, and in which column, the product of the limbs i and j of two thirds counts: u³ = 2.
func cubic(i, j int) (column, times int) { return (i + j) % 3, 1 + (i+j)/3 }

// checkTerms521 stops the generator unless the terms are those of small product k, or of the square of its right
// factor, and their factors fit a word and their sums two.
func checkTerms521(k int, terms []term521) {
	square, missing, most := terms[0].x.at >= rightAt, map[[3]int]int{}, [3]big.Int{}
	count := func(column, i, j, times int) {
		if square && i > j {
			i, j = j, i
		}
		missing[[3]int{column, i, j}] += times
	}
	for n := range 9 {
		column, times := cubic(n/3, n%3)
		count(column, n/3, n%3, times)
	}
	for _, t := range terms {
		require(t.x.k == k && t.y.k == k && t.y.at >= rightAt && square == (t.x.at >= rightAt), "factors of another product")
		require(t.x.most().BitLen() <= 64 && t.y.most().BitLen() <= 64, "factors")
		count(t.column, t.x.i, t.y.i, -t.x.times*t.y.times)
		sum := &most[t.column]
		require(sum.Add(sum, new(big.Int).Mul(t.x.most(), t.y.most())).BitLen() <= 128, "columns")
	}
	for _, n := range missing {
		require(n == 0, "not the terms of a product")
	}
}

// columns521 sums the three columns of small product k. Both factors are 8 times too large, so the high word of a
// column is its part above 58 bits, and the low word has the rest at its top.
func columns521(f *file, k int, terms []term521) {
	checkTerms521(k, terms)
	lo, hi := []Register{R8, R9, R10}, []Register{R11, R12, R13}
	loaded, started := factor521{}, [3]bool{}
	first := left(k, 0)
	if terms[0].x.at >= rightAt { // a square
		first = right(k, 0)
	}
	f.note("multiply %s: factors at %d and %d, doubled at %d; low words to %d, high words to %d", small521(k),
		scratch(first.at).Disp, scratch(right(k, 0).at).Disp, scratch(double(k, 0).at).Disp, lowOf(k, 0).Disp, highOf(k, 0).Disp)
	for _, t := range terms {
		if t.x != loaded {
			f.MOVQ(scratch(t.x.at), RDX)
			loaded = t.x
		}
		if !started[t.column] {
			f.MULXQ(scratch(t.y.at), lo[t.column], hi[t.column])
			started[t.column] = true
			continue
		}
		f.MULXQ(scratch(t.y.at), RAX, RBX)
		f.ADDQ(RAX, lo[t.column])
		f.ADCQ(RBX, hi[t.column])
	}
	for i := range 3 {
		f.MOVQ(lo[i], lowOf(k, i))
		f.MOVQ(hi[i], highOf(k, i))
	}
}

// gathers lists where the words of each small product go: C0 = P0 + u·(P12 − P1 − P2), C1 = P01 − P0 − P1 + u·P2 and
// C2 = P02 − P0 − P2 + P1, where the high words count for the next third. What u multiplies is summed apart. So sum i
// of sums521 counts t^i times; it is in register Y6 + i. On the way sums wrap modulo 2^64: checkProduct521x bounds what
// finish521x carries.
var gathers = [len(karatsuba)]string{
	"c2+low u0+high", // P02
	"u0+low u1+high", // P12
	"c1+low c2+high", // P01
	"c0+low c1-low c2-low c1+high c2-high u0-high", // P0
	"u0-low c1-low c2+low u0+high u1-high c2-high", // P1
	"u0-low u1+low c2-low u2+high u0-high u1-high", // P2
}

var sums521 = []string{"c0", "c1", "c2", "u0", "u1", "u2"}

const firstSum = 6

type share struct {
	sum, sign int
	high      bool
}

func shares(k int) (list []share) {
	for _, s := range strings.Fields(gathers[k]) {
		sum, sign := slices.Index(sums521, s[:2]), map[byte]int{'+': 1, '-': -1}[s[2]]
		require(sum >= 0 && sign != 0 && (s[3:] == "low" || s[3:] == "high"), s)
		list = append(list, share{sum, sign, s[3:] == "high"})
	}
	return list
}

// gather521 adds small product k to the sums. The first three start from 16p, and the others from high words.
func gather521(f *file, k int) {
	var begun [6]bool
	for before := range k {
		for _, s := range shares(before) {
			begun[s.sum] = true
		}
	}
	whose := "this product"
	if k >= len(karatsuba)-delay {
		whose = "the product that waits"
	}
	f.note("gather %s of %s: %s", small521(k), whose, gathers[k])
	f.VMOVDQU(lowOf(k, 0), Y0)
	f.VPSRLQ(imm8(2*movedUp), Y0, Y0)
	high := Op(highOf(k, 0))
	for _, s := range shares(k) {
		sum, from := y(firstSum+s.sum), Op(Y0)
		if s.high {
			from = high
		}
		require(sum != high && (begun[s.sum] || s.sign > 0 && s.high == (s.sum >= 3)), "the start of a sum")
		switch {
		case begun[s.sum] && s.sign > 0:
			f.VPADDQ(from, sum, sum)
		case begun[s.sum]:
			f.VPSUBQ(from, sum, sum)
		case s.high:
			f.VMOVDQU(from, sum)
			high = sum // saves loads
		default:
			f.VPADDQ(biases[s.sum], from, sum)
		}
		begun[s.sum] = true
	}
}

// checkProduct521x stops the generator unless the sums of gather521 make the product, and can be carried for limbs up
// to limb. In terms of the products Ai·Bj of thirds, the low words have to leave Ai·Bj in sum i + j alone, and the high
// words in the next. None is left with a minus, so the columns whose high words a sum takes add up to X ≥ 0. A high
// word is less than 1 below its column over 2^58, so their sum lies within their number of X/2^58. Low words lie in
// [0, 2^58).
func checkProduct521x(limb int64) {
	productRange521x(limb, func(below, above *big.Int) { carriable(below, above, "product") })
}

// productRange521x gives each limb's distance below and above zero, without the bias.
func productRange521x(limb int64, each func(below, above *big.Int)) {
	var left [2][6][9]int    // by low or high word, sum and product of thirds
	var minus, plus [6]int64 // how far each sum may lie from X/2^58
	for k, thirds := range karatsuba {
		for _, s := range shares(k) {
			half := 0
			switch {
			case s.high:
				half = 1
				minus[s.sum]++
				plus[s.sum]++
			case s.sign > 0:
				plus[s.sum] = checkedAdd(plus[s.sum], mask58)
			default:
				minus[s.sum] = checkedAdd(minus[s.sum], mask58)
			}
			for _, i := range thirds {
				for _, j := range thirds {
					left[half][s.sum][3*i+j] += s.sign
				}
			}
		}
	}
	var products [6]int // of thirds in X
	var limbs [3]int    // products of limbs in a column of one
	for n := range 9 {
		column, times := cubic(n/3, n%3)
		limbs[column] += times
		products[n/3+n%3+1]++
		for sum := range 6 {
			want := map[int]int{n/3 + n%3: 1}
			require(left[0][sum][n] == want[sum] && left[1][sum][n] == want[sum-1], "not the product")
		}
	}
	square := new(big.Int).Mul(big.NewInt(limb), big.NewInt(limb))
	high := square.Rsh(square, 58).Int64() + 1 // of a product of limbs
	most := func(sum, column int) *big.Int {
		x := multiple(products[sum]*limbs[column], high)
		return x.Add(x, big.NewInt(plus[sum]))
	}
	for third := range 3 {
		for lane := range 3 { // as finish521x adds them
			times := 1 << upShifts[lane]
			below, above := multiple(times, minus[3+third]), most(3+third, upFrom(lane))
			above.Mul(above, big.NewInt(int64(times)))
			each(below.Add(below, big.NewInt(minus[third])), above.Add(above, most(third, lane)))
		}
	}
}

// delay is the number of small products between the stores of one and its loads.
const delay = 4

// finish521x ends the product that waits, if there is one.
func finish521x(f *file) {
	f.begin("finish521x", "Ends the product that waits for the element at R15, unless R15 is zero, and clears R15. A vector load of words that",
		"were just stored one by one waits for them, so each small product is gathered four small products later, and the last",
		"four inside the next product, which enters at the label last. Y6 to Y11 hold the sums until then.",
		"Registers as in product521x.")
	for k := len(karatsuba) - delay; k < len(karatsuba)-1; k++ {
		gather521(f, k)
	}
	f.label("last")
	f.TESTQ(R15, R15)
	f.JEQ(f.to("none"))
	f.timed(f.unit, nil, func() {
		gather521(f, len(karatsuba)-1)
		f.note("third i is ci + u·ui, carried")
		for i := range 3 {
			c, u := y(firstSum+i), y(firstSum+3+i)
			thirdUp(f, u, firstY)
			f.VPADDQ(u, c, y(i))
		}
		carryThirds(f, R15)
	})
	f.XORL(R15L, R15L)
	f.label("none")
	f.RET()
}

// begun writes the six small products, with the terms of each, and leaves the result waiting for DI.
func begun(f *file, terms func(k int) []term521) {
	for k := range karatsuba {
		columns521(f, k, terms(k))
		if k == delay-1 {
			f.CALL(unitAt("finish521x_last"))
		} else {
			gather521(f, (k+len(karatsuba)-delay)%len(karatsuba))
		}
	}
	f.MOVQ(RDI, R15)
}

func productTerms(k int) (terms []term521) {
	for j := range 3 {
		for i := range 3 {
			if i >= j {
				terms = append(terms, term521{i, left(k, j), right(k, i-j)})
			} else {
				terms = append(terms, term521{i, left(k, j), double(k, i-j+3)})
			}
		}
	}
	return terms
}

func squareTerms(k int) []term521 {
	x0, x1, x2, xx1, xx2 := right(k, 0), right(k, 1), right(k, 2), double(k, 1), double(k, 2)
	return []term521{{0, xx2, xx1}, {1, xx2, x2}, {2, xx2, x0}, {0, x0, x0}, {1, x0, xx1}, {2, x1, x1}}
}

func products521x(f *file) {
	checkProduct521x(most521x)
	f.begin("product521x", "Begins the product of the elements at SI and BP for DI, and ends the one before, which it must not read (finish521x).",
		"An element is A0 + t·A1 + t²·A2 with t = 2^58. A third Ai has three limbs of at most 2^58 + 2^7, as a number in u = t³",
		"with u³ = 2, and a fourth lane that means nothing. With Pi = Ai·Bi and Pij = (Ai + Aj)·(Bi + Bj), the thirds of the product",
		"are P0 + u·(P12 − P1 − P2), P01 − P0 − P1 + u·P2 and P02 − P0 − P2 + P1. Third i is summed as ci + u·ui. Factors are",
		"8 times too large, so that mulx splits a column at bit 58; its high word counts for the next third.",
		"From one product to the next R15 has the element that waits, or 0, and Y6 to Y11 the sums c0 c1 c2 u0 u1 u2. If none",
		"waits, the first three gathers add up old columns, and the sums start anew later. Y5, Y12, Y14 and Y15 have constants.",
		"Changes AX, BX, DX, R8 to R13 and Y0 to Y4.")
	f.timed(f.unit, nil, func() {
		eightfold(f, RSI, left, nil)
		eightfold(f, RBP, right, double)
		begun(f, productTerms)
	})
	f.RET()
	f.begin("square521x", "As product521x, for the square of the element at SI, in six small squares.")
	f.timed(f.unit, nil, func() {
		eightfold(f, RSI, right, double)
		begun(f, squareTerms)
	})
	f.RET()
	for _, u := range [][3]string{{"mul521x", "product521x", mulDoc}, {"SQR521x", "square521x", sqrDoc}} {
		f.begin(u[0], u[2])
		constants521x(f)
		d, a, b, n, step, keptPC := RDI, RSI, RBP, RCX, scratch(countAt), X13
		f.VMOVQ(R15, keptPC)
		f.XORL(R15L, R15L)
		f.MOVQ(RDX, b)
		f.IMUL3Q(imm8(96), RBX, RBX)
		f.MOVQ(RBX, step)
		f.label("element")
		f.CALL(unitAt(u[1]))
		fetch(f, step, RBX)
		f.ADDQ(RBX, b)
		f.ADDQ(imm8(96), a)
		f.ADDQ(imm8(96), d)
		f.DECQ(n)
		f.JNE(f.to("element"))
		f.CALL(unitAt("finish521x"))
		f.VMOVQ(keptPC, R15)
		f.RET()
	}
}

// third521x is the address of a third of an element behind CX.
func third521x(place map[string]int, name string, third int) Mem {
	return byteAt(96*placeOf(place, name)+32*third, RCX)
}

// reads says whether a sum has the name.
func reads(sum, name string) bool {
	return slices.ContainsFunc(summands(sum), func(s summand) bool { return s.name == name })
}

// An input521x lies so many elements behind a pointer.
type input521x struct {
	pointer Mem
	at      int
}

// rounds521x runs a list of rounds (rounds.go) CX times, one product after the other, on the elements at DI. The
// inputs lie behind pointers in the scratch, which step down by an element before each turn. A factor that is a sum is
// added up in vectors into one of the eight elements behind the results, taken in turn, unless it still stands there.
// CX points to the elements, also at the end. The generator stops unless these hold:
//   - A product is stored during the next one, which must not read it. So a round begins with a product that does not.
//   - All products of a round take the values from before it. So none reads a name that the round has written. A sum
//     that was added up before has the old values; it is forgotten at the end of the round.
//   - The sum for a second factor does not take the place of the first.
func rounds521x(f *file, list []round, room int, pointers []Mem, inputs map[string]input521x) {
	require(4*len(list)+8 <= room, "elements behind d")
	place := places(list)
	last := strings.Fields(list[len(list)-1].out)
	waiting, sums := last[len(last)-1], 0
	var written []string // in this round
	element := func(name string, third int) Mem {
		if slices.Contains(written, name) {
			panic(name + " is read after its round wrote it")
		}
		if name == waiting {
			panic(name + " is read before it is stored")
		}
		return third521x(place, name, third)
	}
	factor := func(sum string, to Register) {
		if in, found := inputs[sum]; found {
			fetch(f, in.pointer, to)
			f.LEAQ(byteAt(96*in.at, to), to)
			return
		}
		_, made := place[sum]
		if !made {
			at := 4*len(list) + sums%8
			sums++
			maps.DeleteFunc(place, func(_ string, p int) bool { return p == at })
			place[sum] = at
		}
		if len(summands(sum)) > 1 {
			f.note("%s %s d[%d]", sum, map[bool]string{false: "to", true: "is still in"}[made], place[sum])
		}
		f.LEAQ(element(sum, 0), to)
		if !made {
			sum521x(f, sum, element)
			f.CALL(unitAt("carry521x" + to.Asm()))
		}
	}
	constants521x(f)
	count, keptPC := scratch(countAt), X13
	f.VMOVQ(R15, keptPC)
	f.XORL(R15L, R15L)
	f.MOVQ(RCX, count)
	f.note("d[k] is at 96k(CX)")
	f.MOVQ(RDI, RCX)
	f.label("loop")
	for _, pointer := range pointers {
		fetch(f, pointer, RAX)
		f.SUBQ(imm8(96), RAX)
		f.MOVQ(RAX, pointer)
	}
	for _, r := range list {
		out, a, b := strings.Fields(r.out), strings.Fields(r.a), strings.Fields(r.b)
		lanes := slices.DeleteFunc([]int{0, 1, 2, 3}, func(lane int) bool { return out[lane] == "_" })
		free := slices.IndexFunc(lanes, func(lane int) bool { // begins, since it does not read the product that waits
			return !reads(a[lane]+"+"+b[lane], waiting)
		})
		if free < 0 {
			panic(r.out + ": every product reads " + waiting)
		}
		written = nil
		for _, lane := range slices.Concat(lanes[free:free+1], lanes[:free], lanes[free+1:]) {
			f.note("%s = (%s)·(%s), to d[%d]", out[lane], a[lane], b[lane], placeOf(place, out[lane]))
			factor(a[lane], RSI)
			unit := "square521x"
			if a[lane] != b[lane] {
				factor(b[lane], RBP)
				_, given := inputs[a[lane]]
				_, kept := place[a[lane]]
				require(given || kept, "the second factor takes the place of the first")
				unit = "product521x"
			}
			f.LEAQ(element(out[lane], 0), RDI)
			f.CALL(unitAt(unit))
			waiting, written = out[lane], append(written, out[lane])
		}
		for _, name := range written {
			maps.DeleteFunc(place, func(sum string, _ int) bool { return sum != name && reads(sum, name) })
		}
	}
	if waiting != last[len(last)-1] {
		panic("a turn ends with another product than the last of the list")
	}
	fetch(f, count, RAX)
	f.DECQ(RAX)
	f.MOVQ(RAX, count)
	f.JNE(f.to("loop"))
	f.CALL(unitAt("finish521x"))
	f.VMOVQ(keptPC, R15)
}

// sum521x adds up the thirds of a sum in Y0 to Y2, for carry521x.
func sum521x(f *file, sum string, element func(name string, third int) Mem) {
	terms := summands(sum)
	minus := strings.Count(sum, "-")
	carriable(multiple(minus, most521x), multiple(len(terms)-minus, most521x), sum)
	for i, term := range terms {
		for third := range 3 {
			from, to := element(term.name, third), y(third)
			switch {
			case i == 0:
				f.VMOVDQU(from, to)
			case term.minus:
				f.VPSUBQ(from, to, to)
			default:
				f.VPADDQ(from, to, to)
			}
		}
	}
}

func loops521x(f *file) {
	for _, r := range []Register{RSI, RBP} {
		f.begin("carry521x"+r.Asm(), "Adds 16p to the thirds in Y0 to Y2, carries, and stores them at "+r.Asm()+". Changes Y0 to Y4.")
		plusBias(f)
		carryThirds(f, r)
		f.RET()
	}
	f.begin("TWICE521x", "TWICE. As fastp_plane_double in c/formulas.c, with the names of twiceLines in gen/rounds.go.")
	rounds521x(f, twiceRounds, twiceRoom, nil, nil)
	f.RET()

	f.begin("STEP521x", "STEP. As fastp_step in c/formulas.c, with the names of stepLines in gen/rounds.go. Between turns X stays",
		"as a + D. The scratch has the pointers to the columns and the count.")
	place := places(stepRounds)
	element := func(name string, third int) Mem { return third521x(place, name, third) }
	xs, ns := scratch(pointersAt), scratch(pointersAt+1)
	f.IMUL3Q(imm8(96), RCX, RAX)
	f.ADDQ(RAX, RSI)
	f.ADDQ(RAX, RDX)
	f.MOVQ(RSI, xs)
	f.MOVQ(RDX, ns)
	f.note("D = 0, so that a is X")
	f.VPXOR(X0, X0, X0)
	for third := range 3 {
		f.VMOVDQU(Y0, byteAt(96*placeOf(place, "D")+32*third, RDI))
	}
	rounds521x(f, stepRounds, stepRoom, []Mem{xs, ns}, map[string]input521x{"x": {xs, 0}, "v": {xs, -1}, "n": {ns, 0}, "m": {ns, 1}})
	f.note("X = a + D, in the place of a")
	f.LEAQ(element("a", 0), RSI)
	sum521x(f, "a+D", element)
	f.JMP(unitAt("carry521xSI"))
}

func sums521x(f *file) {
	for _, code := range []string{"ADD", "SUB"} {
		f.begin(code+"521x", code+", carried.")
		carriable(multiple(1, most521x), multiple(2, most521x), code)
		constants521x(f)
		op := map[string]func(...Op){"ADD": f.VPADDQ, "SUB": f.VPSUBQ}[code]
		elements(f, 12, []Register{RDI, RSI, RDX}, func() {
			for i := range 3 {
				f.VMOVDQU(byteAt(32*i, RSI), y(i))
				op(byteAt(32*i, RDX), y(i), y(i))
			}
			if code == "SUB" {
				plusBias(f)
			}
			carryThirds(f, RDI)
		})
	}
}

// words521x writes SET and GET.
func words521x(f *file) {
	f.begin("SET521x", "SET. As set in c/p521.c. Limb j lies in the eight bytes from byte 58j/8 on.")
	for j := range 9 {
		f.MOVQ(byteAt(58*j/8, RSI), RAX)
		f.SHRQ(imm8(58*j%8), RAX)
		f.ANDQ(mask521(0), RAX)
		f.MOVQ(RAX, at(limb521(j), RDI))
	}
	for i := range 3 {
		f.MOVQ(I32(0), at(4*i+3, RDI))
	}
	f.RET()
	f.begin("GET521x", "GET. As get and canonical in c/p521.c, with the limbs put in order first. Bytes as in SET521x.")
	for j := range 9 {
		f.MOVQ(at(limb521(j), RSI), RAX)
		f.MOVQ(RAX, viaR8(j))
	}
	d, from, to, limbs, carry, c := RDI, RSI, RDX, R8, RAX, RBP
	f.note("x = r + c·2^521")
	f.MOVQ(limbs, from)
	f.XORL(carry.As32(), carry.As32())
	f.MOVQ(limbs, to)
	f.CALL(unitAt("ripple"))
	f.note("r + c + 1, for its carry alone")
	f.MOVQ(carry, c)
	f.INCQ(carry)
	f.MOVQ(limbs, from)
	f.LEAQ(at(10, limbs), to)
	f.CALL(unitAt("ripple"))
	f.note("r + c, plus 1 and without bit 521 if that is p or more")
	f.ADDQ(c, carry)
	f.MOVQ(limbs, to)
	f.CALL(unitAt("ripple"))
	f.VPXOR(X0, X0, X0)
	f.VMOVDQU(Y0, ptr(d))
	f.VMOVDQU(Y0, at(4, d))
	f.VMOVQ(X0, at(8, d))
	for j := range 9 {
		f.MOVQ(viaR8(j), RAX)
		f.SHLQ(imm8(58*j%8), RAX)
		f.ORQ(RAX, byteAt(58*j/8, d))
	}
	f.RET()
	f.begin("ripple", "From SI to DX, with the carry in AX. Changes BX. As ripple in c/p521.c.")
	for j := range 9 {
		f.ADDQ(at(j, from), carry)
		f.MOVQ(carry, RBX)
		f.ANDQ(mask521(j), RBX)
		f.MOVQ(RBX, at(j, to))
		f.SHRQ(imm8(bits521(j)), carry)
	}
	f.RET()
}

func mulx521(f *file) {
	products521x(f)
	finish521x(f)
	mov(f, "521", 12)
	loops521x(f)
	sums521x(f)
	scan(f, "521", 9, 12, func() {
		f.note("p − z is the complement within each limb")
		f.SHRQ(imm8(6), RBX)
		f.VMOVQ(RBX, X11)
		for j := range 9 {
			if j == 8 {
				f.VPSRLQ(imm8(1), X11, X11)
			}
			f.VPXOR(X11, xmm(j), X12)
			f.VMOVQ(X12, at(limb521(j), RDI))
		}
	})
	words521x(f)
}
