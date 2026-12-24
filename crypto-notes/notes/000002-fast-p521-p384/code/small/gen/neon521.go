package main

import (
	"fmt"
	"strings"
)

// P-521 in NEON, one element across two lanes (chapter 10). It has eighteen signed limbs a[i] at the bits 29i, with
// |a[i]| ≤ 2^28 + 2^6, the last ≤ 2^27 + 2^6. With u = 2^261, so that u² = 2, word i is the pair P(i) = (a[i], a[i+9]),
// which stands for a[i] + u·a[i+9], and u·P(i) is Q(i) = (2·a[i+9], a[i]). TestRanges follows the text: no lane
// overflows, and results are right and in these ranges. Five registers, and the memory, hold the words in this order.
// It puts the first two words of each third in one register, so that one sub takes their difference of thirds.
var order521 = [9]int{0, 1, 3, 4, 6, 7, 2, 5, 8}

// A pair is a half of a register.
type pair struct{ reg, half int }

// pairAt returns word i of an element in the registers from r on.
func pairAt(r, i int) pair {
	for k, word := range order521 {
		if word == i {
			return pair{r + k/2, k % 2}
		}
	}
	panic(i)
}

// mla adds (op smlal) or sets (smull) the product of the pair m and limb h of the pair x.
func mla(f *file, op string, column int, m, x pair, h int, remark string) {
	if m.half == 0 {
		f.op("%s %s, v%d.2s, v%d.s[%d] // %s", op, v2(column), m.reg, x.reg, 2*x.half+h, remark)
	} else {
		f.op("%s2 %s, v%d.4s, v%d.s[%d] // %s", op, v2(column), m.reg, x.reg, 2*x.half+h, remark)
	}
}

// The constants lie in the frame, at these offsets. Column 8 has its own ("top"), since its second limb has 28 bits.
const (
	masks       = frameConstants
	offs        = frameConstants + 32
	wraps       = frameConstants + 64
	halfTop     = frameConstants + 96
	shifts      = frameConstants + 112
	centreTop   = frameConstants + 128
	carryShifts = frameConstants + 136
	maskTop     = frameConstants + 144
)

var constants521 = [][2]int64{
	{1<<29 - 1, 1<<29 - 1}, {1<<29 - 1, 1<<28 - 1}, // masks, for a column and for the top one
	{-1 << 57, -1 << 57}, {-1 << 57, -1 << 56}, // offs; the second for the columns 7 and 8, next to limb 17
	{-29, -28}, {1<<57 + 1<<28, 1<<57 + 1<<28}, // wraps: the shifts of the top carry, and the halves for two columns
	{1 << 28, 1 << 27},             // halfTop
	{1, 1},                         // shifts (1, 0, 1, 0)
	{1<<28 + 1<<59, 1 << 32},       // centreTop (2^28, 2^27), carryShifts (0, 1)
	{1<<29 - 1 + (1<<28-1)<<32, 0}, // maskTop
}

// storeConstants writes them.
func storeConstants(f *file) {
	if frameConstants+16*len(constants521) > frameDIT {
		panic("the constants do not fit their places")
	}
	f.note("the constants of the fields")
	f.op("add x14, sp, #%d", frameConstants)
	names := []string{"P-521: masks of a column", "masks of column 8",
		"−2^57 for bif", "(−2^57, −2^56) for the columns 7 and 8", "shifts for the carries of column 8", "2^57 + 2^28 for even columns",
		"(2^28, 2^27) for column 8", "shifts (1, 0, 1, 0)", "(2^28, 2^27) and shifts (0, 1) for word 8", "masks of word 8"}
	for i, c := range constants521 {
		f.note("sp + %d: %s", frameConstants+16*i, names[i])
		for half, x := range c {
			f.op("mov x%d, #%#x", 12+half, uint64(x)&0xffff)
			for k := 16; k < 64; k += 16 {
				if piece := uint64(x) >> k & 0xffff; piece != 0 {
					f.op("movk x%d, #%#x, lsl #%d", 12+half, piece, k)
				}
			}
		}
		f.op("stp x12, x13, [x14], #16")
	}
}

// timesU sets the registers from to on to u times those from r on, and names the results. v31 holds the shifts
// (1, 0, 1, 0).
func timesU(f *file, to, r int, names func(i int) string) {
	for i := range 5 {
		f.op("rev64 %s, %s // %s", v4(to+i), v4(r+i), names(i))
		f.op("ushl %s, %[1]s, v31.4s // %s", v4(to+i), names(i))
	}
}

// wordsIn names the words in register i of an element, such as P(0) P(1).
func wordsIn(name string, i int) string {
	if i == 4 {
		return name + "(8)"
	}
	return fmt.Sprintf("%s(%d) %[1]s(%[3]d)", name, order521[2*i], order521[2*i+1])
}

// close521NEON carries the columns c and stores the limbs.
func close521NEON(f *file, c [9]int, to string, quick bool) {
	carry521NEON(f, c, quick)
	vectors(f, "st", 0, 9, to, 0)
}

// carry521NEON carries the columns c, each of two 64-bit sums, to limbs in v0 to v4. To centre the limbs, each gets 2^28
// (limb 17: 2^27) before it is cut to its width: the even columns add it themselves, and add 2^57 for the column above.
// Without quick, the carry runs through the columns 0 to 8, round to 0 and on to 1, and centre takes the 2^28 off. With
// quick, all columns carry at once, twice, which has more instructions and a shorter chain; the first cut (bif) sets the
// bits above a limb to those of −2^57, whose carry takes the 2^28 off the column above. It uses v0 to v7, and without
// quick v28, v29 and v31.
func carry521NEON(f *file, c [9]int, quick bool) {
	// Each constant has a register for a column and, behind it, one for the top.
	const mask, off, shift, half, around = 0, 2, 4, 5, 7
	top := func(k, from int) int { // 1 for the columns from there on
		if k >= from {
			return 1
		}
		return 0
	}
	f.note("carry: from columns to limbs")
	f.op("ldp q%d, q%d, [sp, #%d] // masks", mask, mask+1, masks)
	f.op("ldp q%d, q%d, [sp, #%d] // shifts (−29, −28); 2^57 + 2^28", shift, half, wraps)
	f.op("ldr q%d, [sp, #%d] // (2^28, 2^27)", half+1, halfTop)
	for k := 0; k < 9; k += 2 {
		f.op("add %s, %[1]s, %s // column %d, bias", v2(c[k]), v2(half+top(k, 8)), k)
	}
	carry := func(k int) { f.op("ssra %s, %s, #29 // column %d, carry of %d", v2(c[k]), v2(c[k-1]), k, k-1) }
	cut := func(k int) { f.op("and %s, %[1]s, %s // column %d, cut", v16(c[k]), v16(mask+top(k, 8)), k) }
	wrap := func() { // limb 8 carries to limb 9, and limb 17 to limb 0, so the two change halves
		f.op("sshl %s, %s, %s // carries of column 8", v2(around), v2(c[8]), v2(shift))
		f.op("ext %s, %[1]s, %[1]s, #8 // carries of column 8, halves changed", v16(around))
	}
	wrapped := func() { f.op("add %s, %[1]s, %s // column 0, carry of 8", v2(c[0]), v2(around)) }
	if quick {
		f.op("ldp q%d, q%d, [sp, #%d] // −2^57; (−2^57, −2^56)", off, off+1, offs)
		for step := range 2 {
			wrap()
			for k := 8; k >= 0; k-- {
				if step == 0 {
					f.op("bif %s, %s, %s // column %d, cut; its carry undoes the bias of the column above", v16(c[k]), v16(off+top(k, 7)), v16(mask+top(k, 8)), k)
				} else {
					cut(k)
				}
				if k > 0 {
					carry(k)
				}
			}
			wrapped()
		}
	} else {
		for k := 1; k < 9; k++ {
			carry(k)
		}
		wrap()
		cut(0)
		cut(1)
		wrapped()
		carry(1)
		cut(0)
	}
	for k := range 5 {
		f.op("uzp1 %s, %s, %s // %s", v4(k), v4(c[order521[2*k]]), v4(c[order521[min(2*k+1, 8)]]), wordsIn("P", k))
	}
	if !quick {
		centre(f, 1)
	}
}

// centre cuts the limbs in v[from] to v4 to their widths, and takes half of that off those in v0 to v4.
func centre(f *file, from int) {
	f.op("movi v28.4s, #0x10, lsl #24 // 2^28")
	f.op("ldr d29, [sp, #%d] // (2^28, 2^27)", centreTop)
	f.op("ldr d31, [sp, #%d] // masks of P(8)", maskTop)
	for i := range 5 {
		if i == 4 {
			f.op("and v4.16b, v4.16b, v31.16b // P(8), cut")
		} else if i >= from {
			f.op("bic %s, #0xe0, lsl #24 // %s, cut", v4(i), wordsIn("P", i))
		}
		f.op("sub %s, %[1]s, %s // %s, less the bias", v4(i), v4(28+i/4), wordsIn("P", i))
	}
}

// mul521NEON is a Toeplitz product in blocks of three, as in p521.c. Let tape(l) be P(l), Q(l+9) or 2·P(l+18) of a. Column
// k is the sum of tape(k − j)·b[j] over j < 18, one instruction a term. For each half h of b, with thirds X0, X1, X2,
// T(s) the block around tape(s − 9h), and W(s) that of w(l) = tape(l−3) + tape(l) + tape(l+3): A = T(−3)·(X1 − X2),
// B = T(0)·(X2 − X0), C = T(3)·(X0 − X1), and the thirds are A − B + W(−3)·X2, C − A + W(0)·X1, B − C + W(3)·X0. The first
// is T(0)·X0 + T(−3)·X1 + T(−6)·X2, since W(−3) = T(−6) + T(−3) + T(0). Sums wrap modulo 2^64. A finished column is below
// 33.1·2^56 in size: limb 0 counts 1 + 2·17 products, and the two doubled ones with limb 17 are half as large.
// It returns the registers of the columns. A and B take the registers of b, so it loads b a second time.
// The operand a of MUL may be a sum of two (PLUS), which only the second factor can be, so the operands trade places.
func mul521NEON(f *file, aAgain string) [9]int {
	a := "{a}"
	return product521NEON(f, func(r int) { vectors(f, "ld", r, 9, "{b}", 0) }, func(r int) {
		vectors(f, "ld", r, 9, a, 0)
		a = aAgain
	})
}

// product521NEON has a and b loaded to the registers from r on.
func product521NEON(f *file, a, b func(r int)) [9]int {
	const p, q, pp, x, abc = 0, 5, 10, 15, 20
	f.note("factors: P, Q and 2·P of a, and the differences of thirds of b")
	f.op("ldr q31, [sp, #%d] // shifts (1, 0, 1, 0)", shifts)
	a(p)
	b(abc)
	timesU(f, q, p, func(i int) string { return wordsIn("Q", i) })
	for i := 1; i < 5; i++ { // A, B and C need neither 2·P(0) nor 2·P(1), so the register pp is free
		f.op("add %s, %s, %[2]s // %s", v4(pp+i), v4(p+i), wordsIn("2P", i))
	}
	for i := range 3 {
		f.op("sub %s, %s, %s // X%d − X%d, words 0 and 1", v4(x+i), v4(abc+(i+1)%3), v4(abc+(i+2)%3), (i+1)%3, (i+2)%3)
	}
	f.op("ext %s, %s, %s, #8 // words 5 and 8 of b", v16(x+3), v16(abc+3), v16(abc+4))
	f.op("zip1 %s, %s, %s // words 8 and 2 of b", v2(x+4), v2(abc+4), v2(abc+3))
	f.op("sub %s, %s, %s // X0 − X1, word 2", v4(pp), v4(abc+3), v4(x+3))
	f.op("sub %s, %[1]s, %s // X1 − X2 and X2 − X0, word 2", v4(x+3), v4(x+4))
	tape := func(l int) pair { return pairAt([]int{pp, q, p}[(l+18)/9], (l+18)%9) }
	block := func(op string, c []int, m func(int) pair, s int, v ...pair) {
		for h := range 2 {
			for j := range 3 {
				for i := range 3 {
					mla(f, op, c[i], m(s-9*h+i-j), v[j], h, fmt.Sprintf("row %d, (%d)·[%d]", i, s-9*h+i-j, j+9*h))
				}
				op = "smlal"
			}
		}
	}
	f.note("A: T(−3)·(X1 − X2)")
	block("smull", []int{abc, abc + 1, abc + 2}, tape, -3, pair{x, 0}, pair{x, 1}, pair{x + 3, 0})
	f.note("B: T(0)·(X2 − X0)")
	block("smull", []int{abc + 3, abc + 4, abc + 5}, tape, 0, pair{x + 1, 0}, pair{x + 1, 1}, pair{x + 3, 1})
	f.note("C: T(3)·(X0 − X1)")
	block("smull", []int{abc + 6, abc + 7, abc + 8}, tape, 3, pair{x + 2, 0}, pair{x + 2, 1}, pair{pp, 0})
	f.note("thirds: A − B, C − A and B − C")
	var c [9]int
	for i := range 3 {
		c[i], c[3+i], c[6+i] = []int{29, 30, abc + 6}[i], abc+i, abc+3+i
		f.op("sub %s, %s, %s // column %d, A − B", v2(c[i]), v2(abc+i), v2(abc+3+i), i)
		f.op("sub %s, %s, %[1]s // column %[3]d, C − A", v2(abc+i), v2(abc+6+i), 3+i)
		f.op("sub %s, %[1]s, %s // column %d, B − C", v2(abc+3+i), v2(abc+6+i), 6+i)
	}
	f.note("W: w(l) for l from 5 down to −4, in place of a; Q of these are w(l − 9), and w(−14) is 2·w(4); b again")
	f.ops("add v10.4s, v0.4s, v1.4s // P(0) + P(3), P(1) + P(4)", // P is in v0 to v4, Q in v5 to v9, and v10 to v12 are free
		"add v11.4s, v6.4s, v7.4s // Q(3) + Q(6), Q(4) + Q(7)",
		"add v1.4s, v10.4s, v7.4s // w(0) w(1)",
		"add v2.4s, v10.4s, v2.4s // w(3) w(4)",
		"add v0.4s, v0.4s, v11.4s // w(-3) w(-2)",
		"zip1 v10.2d, v8.2d, v3.2d // Q(2) P(2)",
		"zip2 v11.2d, v8.2d, v3.2d // Q(5) P(5)",
		"zip1 v12.2d, v9.2d, v4.2d // Q(8) P(8)",
		"zip1 v9.2d, v9.2d, v9.2d // Q(8) Q(8)",
		"zip1 v3.2d, v3.2d, v3.2d // P(2) P(2)",
		"add v4.4s, v10.4s, v11.4s // Q(2) + Q(5), P(2) + P(5)",
		"add v3.4s, v3.4s, v11.4s // P(2) + Q(5), P(2) + P(5)",
		"add v4.4s, v4.4s, v12.4s // w(-4) w(5)",
		"add v3.4s, v3.4s, v9.4s // w(-1) w(2)")
	ws := [5][2]int{{-3, -2}, {0, 1}, {3, 4}, {-1, 2}, {-4, 5}} // the l of w(l) in v0 to v4
	timesU(f, q, p, func(i int) string { return fmt.Sprintf("w(%d) w(%d)", ws[i][0]-9, ws[i][1]-9) })
	f.op("add v10.4s, v2.4s, v2.4s // w(-15) w(-14)")
	w := func(l int) pair {
		if l == -14 {
			return pair{10, 1}
		}
		for r, first := range ws {
			for half, k := range first {
				if l == k || l == k-9 {
					return pair{r + (k-l)/9*q, half}
				}
			}
		}
		panic(l)
	}
	b(x)
	for k := 0; k < 9; k += 3 {
		f.note("columns %d to %d: W(%d)·X%d is added", k, k+2, k-3, 2-k/3)
		block("smlal", c[k:], w, k-3, pairAt(x, 6-k), pairAt(x, 7-k), pairAt(x, 8-k))
	}
	return c
}

// loadWords521 joins the limbs of the element at the register from to nine words w[i] = a[2i] + 2^29·a[2i+1].
func loadWords521(f *file, w []string, from string, t []string) {
	f.op("mov %s, %s", t[7], from)
	for i := range 9 {
		// The pair has the limbs i and i + 9, one even and one odd. An even limb starts its word, and an odd one is added
		// to it. Limb 9 waits in t[0] for limb 8.
		p, limbs := pairAt(0, i), [2]string{w[i/2], t[min(i, 1)+i/2%2]}
		word, odd := w[(i+9)/2], limbs[1]
		if i%2 == 1 {
			limbs = [2]string{t[3+i/2%2], w[(i+9)/2]}
			word, odd = w[i/2], limbs[0]
		}
		f.op("ldpsw %s, %s, [%s, #%d] // limbs %d and %d", limbs[0], limbs[1], t[7], 16*p.reg+8*p.half, i, i+9)
		if i > 0 {
			f.op("add %s, %[1]s, %s, lsl #29", word, odd)
		}
	}
	f.op("add %s, %[1]s, %s, lsl #29", w[4], t[0])
}

// mul521Words is a schoolbook product in general registers, of the elements at x7 and x8, on nine signed words at the
// bits 58i. It leaves the columns in the frame, as pairs for close521NEON. It keeps only x30. Words are below 2^57.1 in size
// and a column counts 17 products at most, so its part above 2^58 is below 2^60.3.
func mul521Words(f *file, square bool) {
	a, b, t := xs(0, 9), xs(9, 9), xs(19, 8)
	f.note("factors: a in %s to %s, b or 2·a in %s to %s", a[0], a[8], b[0], b[8])
	if !square {
		loadWords521(f, b, "x8", t)
	}
	loadWords521(f, a, "x7", t)
	for i := 1; i < 9 && square; i++ { // then b is 2a
		f.op("add %s, %s, %[2]s", b[i], a[i])
	}
	// term returns the factors of a[i]·b[j] in column k. Terms with i > k lie above 2^522 = 2 and count twice.
	term := func(i, j, k int) (x, y string) {
		x, y = a[i], b[j]
		if !square {
			if i == k+1 { // columns fall, so from here on a[i] is only met doubled
				f.op("add %s, %[1]s, %[1]s", x)
			}
			return x, y
		}
		if i == j { // off the diagonal a term stands for two
			y = a[i]
		}
		if i > k {
			x = b[i]
		}
		return x, y
	}
	f.note("terms: i·j is a[i]·b[j], doubled above 2^522 and, in a square, off the diagonal")
	lo, hi := func(k int) string { return t[k%3] }, func(k int) string { return t[3+k%2] }
	// 2^(58k) is the place of limb 2k. A column fills 58 bits, so it is not short in the sense of columns384.
	store := func(k int) {
		halves := zeros(2)
		halves[2*k/9] = lo(k)
		f.op("stp %s, %s, [sp, #%d] // stores column %d at limb %d", halves[0], halves[1], frameColumns+16*(2*k%9), k, 2*k)
	}
	for top := 8; top >= 0; top -= 2 { // two columns in turn
		for i := range 9 {
			for k := top; k >= max(top-1, 0); k-- {
				j := (k - i + 9) % 9
				x, y := term(i, j, k)
				if square && i > j {
					continue
				}
				remark := fmt.Sprintf(" // column %d, %d·%d", k, i, j)
				if i == 0 {
					together(f, "mul "+lo(k)+", "+x+", "+y, "smulh "+hi(k)+", "+x+", "+y+remark)
				} else {
					together(f, "mul x24, "+x+", "+y, "smulh x25, "+x+", "+y,
						"adds "+lo(k)+", "+lo(k)+", x24", "adc "+hi(k)+", "+hi(k)+", x25"+remark)
				}
			}
		}
		for k := top; k >= max(top-1, 0); k-- { // what lies above 58 bits joins the column above
			f.op("extr %s, %[1]s, %s, #58 // column %d, cut", hi(k), lo(k), k)
			f.op("and %s, %[1]s, #%#x // column %d, cut", lo(k), mask58, k)
			if k == 8 {
				f.op("add %s, %s, %[2]s", t[7], hi(k))
			} else {
				f.op("add %s, %[1]s, %s", lo(k+1), hi(k))
				store(k + 1)
			}
		}
	}
	f.op("add %s, %[1]s, %s", lo(0), t[7])
	store(0)
}

func products521(f *file) {
	unit(f, "step=x30 bits=x6 d2=x6 a2=x7 b2=x8 n2=x9 test=w10 code2=w11",
		"MUL, MULBY and SQR on P-521. With FASTP_PAIRS two products run side by side, one in vector and one in general registers",
		"(chapter 10). They are neighbours in one instruction, or the last of an instruction and the first of the next, if that",
		"is a product too and has no factor at the result of the other. Operands do not overlap in part (machine.h), so",
		"neighbours need no check and equal addresses tell the rest. Both read their factors before either is stored, and are",
		"stored in order, so the results are those of one after the other. Factors at one address make a square.",
		"\n * An element of neon521 has eighteen signed limbs a[i] at the bits 29i, with |a[i]| ≤ 2^28 + 2^6, the last ≤ 2^27 + 2^6.",
		"All units take and give these ranges. Word i is the pair P(i) = (a[i], a[i+9]), and the words lie in the order "+listed(order521[:])+".",
		"\n * Parts run interleaved. A note stands above the first instruction of its part, and the part beside each.",
		"Q(i) = (2·a[i+9], a[i]) is 2^261·P(i), tape(l) is P(l), Q(l+9) or 2·P(l+18), and w(l) = tape(l−3) + tape(l) + tape(l+3).",
		"X0, X1, X2 are the thirds of each half of b. T(s) and W(s) are the blocks of three rows around tape(s) and w(s), for",
		"the high half of b around s − 9. In them (l)·[j] is tape(l) or w(l) times limb j, counted from the first limb of the",
		"third. In a square, P(i)·2a3 is P(i) times twice limb 3. A column in vector registers is a pair, at the limbs k and",
		"k + 9; one in general registers lies at the bits 58k. Carries add a bias of half a limb, to centre the limbs.")
	if code("MULBY") != code("MUL")+1 || code("SQR") != code("MUL")+2 {
		panic("the codes of products are not in a row")
	}
	f.let("mul", code("MUL"), "mulby", code("MULBY"), "sqr", code("SQR"))
	asm(f, `
	LMUL521:
	LMULBY521:
	LSQR521:
		mov {step}, #72
		cmp {code}, #{mulby}            // SQR has b = a, MULBY keeps its b
		csel {b}, {a}, {b}, hi
		csel {step}, xzr, {step}, eq
	Lproduct521:
		ldr {bits}, [sp, #{framePairs}]
		cbz {bits}, Lsmall521
		cmp {code}, #{sqr}
		ccmp {n}, #3, #0, ne
		b.hs Lthree521
		add {d2}, {d}, #72
		add {a2}, {a}, #72
		add {b2}, {b}, {step}
		subs {n2}, {n}, #1
		b.ne Lpair521
		ldr {op}, [{pc}]                // the next instruction
		sub {test}, {w:op}, #{mul}      // MUL, MULBY, SQR or ADD, which leaves at b.hi
		tst {test}, #252
		b.ne Lsingle521
		ubfx {d2}, {op}, #16, #16
		ubfx {a2}, {op}, #32, #16
		lsr {b2}, {op}, #48
		ubfx {n2}, {op}, #8, #8
		add {d2}, {mem}, {d2}, lsl #3
		add {a2}, {mem}, {a2}, lsl #3
		add {b2}, {mem}, {b2}, lsl #3
		and {code2}, {w:op}, #255
		cmp {code2}, #{sqr}
		csel {b2}, {a2}, {b2}, eq
		b.hi Lsingle521
		cmp {a2}, {d}                   // a factor at the result of the first
		ccmp {b2}, {d}, #4, ne
		b.eq Lsingle521
		add {pc}, {pc}, #8              // the unit goes on with the next instruction
		mov {code}, {code2}
		mov {step}, #72
		cmp {code}, #{mulby}
		csel {b2}, {a2}, {b2}, hi       // no effect: the csel above has done it
		csel {step}, xzr, {step}, eq
	Lpair521:                           // saves d and a of the first, and the operands of the second, from which the loop goes on; x5 is padding
		stp {d}, {a}, [sp, #0]`)
	words(f, "st", []string{"{d2}", "{a2}", "{b2}", "{n2}", "{step}", "x5"}, "sp", framePair)
	f.ops("cmp {a2}, {b2}", "b.eq Lpair521_square")
	pair := func(square bool) {
		weave(f, func(f *file) {
			f.heading("first: in vector registers")
			f.op("ldr x30, [sp, #8] // the address of a")
			first := mul521NEON(f, "x30")
			f.heading("second: in general registers, to columns in the frame")
			mul521Words(f, square)
			f.heading("first")
			f.op("ldr x30, [sp] // the address of d")
			close521NEON(f, first, "x30", false)
			f.heading("second: its columns as pairs, and the addresses")
			var second [9]int
			for k := range second {
				second[k] = 15 + k
				f.op("ldr q%d, [sp, #%d] // limbs %d and %d", second[k], frameColumns+16*k, k, k+9)
			}
			words(f, "ld", []string{"{d}", "{a}", "{b}", "{n}", "{step}", "x5"}, "sp", framePair)
			close521NEON(f, second, "{d}", true)
		})
		f.op("b Lproduct521_done")
	}
	f.note("mul521NEON beside mul521Words, in the order of weave")
	pair(false)
	f.note("the same with a square in general registers")
	f.line("Lpair521_square:")
	pair(true)
	f.line("Lsmall521:")
	f.ops("cmp {n}, #3", "b.hs Lthree521")
	f.note("mul521NEON alone")
	f.line("Lsingle521:")
	f.ops("cmp {a}, {b}", "b.eq Lsquare521")
	weave(f, func(f *file) { close521NEON(f, mul521NEON(f, "{a}"), "{d}", false) })
	f.op("b Lproduct521_done")
	f.note("sqr521NEON")
	f.line("Lsquare521:")
	weave(f, sqr521NEON)
	asm(f, `
	Lproduct521_done:
		add {d}, {d}, #72
		add {a}, {a}, #72
		add {b}, {b}, {step}
		sub {n}, {n}, #1
		cbnz {n}, Lproduct521
		b Lnext521`)
}

// sqr521NEON takes the products P(i)·P(j) for i ≤ j, in two instructions each.
func sqr521NEON(f *file) {
	vectors(f, "ld", 0, 9, "{a}", 0)
	close521NEON(f, square521NEON(f), "{d}", false)
}

// square521NEON returns the columns of the square of v0 to v4.
func square521NEON(f *file) [9]int {
	const p, q, pp = 0, 5, 10
	f.note("factors: P, Q and 2·P")
	f.op("ldr q31, [sp, #%d] // shifts (1, 0, 1, 0)", shifts)
	timesU(f, q, p, func(i int) string { return wordsIn("Q", i) })
	for i := range 5 {
		f.op("add %s, %s, %[2]s // %s", v4(pp+i), v4(p+i), wordsIn("2P", i))
	}
	c := [9]int{15, 16, 17, 18, 19, 20, 21, 22, 23}
	for i := range 9 {
		f.note("row %d: the products of P(%[1]d) and P(j) for j ≥ %[1]d", i)
		for h := range 2 {
			for j := i; j < 9; j++ {
				x, op := pairAt(pp, j), "smlal"
				if i == j {
					x = pairAt(p, j)
				}
				if i+h == 0 {
					op = "smull"
				}
				mla(f, op, c[(i+j)%9], pairAt([]int{p, q, pp}[h+(i+j)/9], i), x, h, fmt.Sprintf("column %d, %s(%d)·%sa%d",
					(i+j)%9, []string{"P", "Q", "2P"}[h+(i+j)/9], i, []string{"2", ""}[oneIf(i == j)], j+9*h))
			}
		}
	}
	return c
}

func sum521NEON(f *file) {
	unit(f, "", "SET, ADD and SUB on P-521. They end in one step of carries, all limbs at once. SET has n = 1, so it",
		"leaves the loop of the other two at once.")
	w := xs(5, 9)
	f.line("LSET521:")
	words(f, "ld", w, "{a}", 0)
	for k, i := range order521 {
		cutLimb(f, "x14", w, 29, i)
		cutLimb(f, "x15", w, 29, i+9)
		f.op("orr x14, x14, x15, lsl #32")
		f.op("str x14, [{d}, #%d] // P(%d)", 8*k, i)
	}
	vectors(f, "ld", 0, 9, "{d}", 0)
	f.op("b Lcarry521")
	for _, op := range []string{"ADD", "SUB"} {
		f.line("L%s521:", op)
		vectors(f, "ld", 0, 9, "{a}", 72)
		vectors(f, "ld", 16, 9, "{b}", 72)
		for i := range 5 {
			f.op("%s %s, %[2]s, %s", strings.ToLower(op), v4(i), v4(16+i))
		}
		if op == "ADD" {
			f.op("b Lcarry521")
		}
	}
	f.line("Lcarry521:")
	step521NEON(f)
	vectors(f, "st", 0, 9, "{d}", 72)
	if code("ADD")%2 != 0 || code("SUB")%2 != 1 {
		panic("the low bit of the code tells SUB from ADD")
	}
	f.ops("sub {n}, {n}, #1", "cbz {n}, Lnext521", "tbz {op}, #0, LADD521", "b LSUB521")
}

// step521NEON is one step of carries on v0 to v4. centre sets v28 and v29 a second time.
func step521NEON(f *file) {
	f.note("one step of carries: the bias, the limbs cut and centred, and the carry of the limb below")
	f.op("movi v28.4s, #0x10, lsl #24 // 2^28")
	f.op("ldr d29, [sp, #%d] // (2^28, 2^27)", centreTop)
	f.op("ldr d30, [sp, #%d] // shifts (0, 1)", carryShifts)
	for i := range 5 {
		f.op("add %s, %[1]s, %s", v4(i), v4(28+i/4))
	}
	asm(f, `
		ushl v5.4s, v4.4s, v30.4s       // limb 17 twice, so that its carry too starts at bit 29
		rev64 v5.4s, v5.4s
		zip1 v5.2d, v5.2d, v0.2d        // v5 to v9: the words below those of v0 to v4
		zip1 v6.2d, v3.2d, v1.2d
		ext v7.16b, v3.16b, v2.16b, #8
		zip2 v8.2d, v0.2d, v1.2d
		ext v9.16b, v2.16b, v2.16b, #8`)
	centre(f, 0)
	for i := range 5 {
		f.op("ssra %s, %s, #29 // %s, carry", v4(i), v4(5+i), wordsIn("P", i))
	}
}

func field521A64(f *file) {
	products521(f)
	twice521NEON(f)
	twiceSmall521(f)
	sum521NEON(f)
	openLanes(f, "521", 9)
	moves(f, "521", 9)
	scanA64(f, "521", 9, func() { negateLanes(f, 9) })
	unit(f, "", "GET adds 2p, joins the limbs in pairs, carries once, to r < 2^521 and c < 4, and reduces r + c.",
		"sve521 enters at Lget521 with nine words at the bits 58i in x5 to x13, none negative.")
	w := xs(5, 9)
	f.line("LGET521:")
	address := func(i int) string { p := pairAt(0, i%9); return fmt.Sprintf("[{a}, #%d]", 16*p.reg+8*p.half+4*(i/9)) }
	for i := range 9 {
		f.op("ldrsw %s, %s // limb %d", w[i], address(2*i), 2*i)
		f.op("ldrsw x14, %s // limb %d", address(2*i+1), 2*i+1)
		f.op("mov x15, #%#x // word %d of 2p", 2*(mask58>>(i/8)), i)
		f.op("add %s, %[1]s, x14, lsl #29", w[i])
		f.op("add %s, %[1]s, x15", w[i])
	}
	f.line("Lget521:")
	for i := range 8 {
		f.op("add %s, %[1]s, %s, lsr #58", w[i+1], w[i])
		f.op("and %s, %[1]s, #%#x", w[i], mask58)
	}
	f.op("lsr x14, %s, #57", w[8])
	f.op("and %s, %[1]s, #%#x", w[8], mask58>>1)
	pack(f, w, 58)
	chain(f, "add", w, w, append([]string{"x14"}, zeros(8)...))
	f.ops("mov {b}, {mem}", "b Lreduce") // p is in the first slot
}
