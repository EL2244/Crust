package main

import (
	"crypto/elliptic"
	"encoding/json"
	"fmt"
	"os"
	"slices"
	"strings"
)

// [k]P on P-384 for cores with quick products of words, by 64 signed windows of six bits and one table (chapter 4).
//
// K is the odd one of k and n − k, and K = Σ d_i·64^i with odd digits from −63 to 63. The table has P, 3P, … 63P over
// one denominator F, which takes up Z of P, so the chain runs on the curve with a = −3F⁴, where the entries are affine.
//
// No addition meets equal or opposite points, and no doubling meets O, so Z is not zero. P has order n, so multiples
// have to differ from zero and from each other, also in sign, modulo n. The table adds −P to −2P, and odd multiples up
// to 15 to 6, 12, 24 and 48. The chain doubles multiples of an odd m by powers of two, and adds d_i to 64m, where
// 64m + d_i is K/64^i, rounded to an odd number: 64m ± d_i is odd, and below n in size but for i = 0. There the sum is K,
// and the difference K − 2d_0 is n only for K = n − 102, with d_0 = −51. That value is taken as −(n + 102), where d_0 is
// 25 and the difference n + 52. In the note's proofs this is p384Six of Scalar/WindowSchemes.lean, and
// Routines/A64/Times384/Main.lean has the theorem on the text.
//
// Branches go by counters, addresses by counters too, and look-ups read whole tables. DIT, the probe of the stack and its
// clearing are the machine's (a64.go, a64routines.go).
//
// All steps follow from one rule (chapter 2). Let two points lie over one denominator, which a and b take up, as (x1, n1 = 2y1)
// and (x2, n2), on a line of slope m, the tangent if they are equal. The line meets the curve again in the opposite of their sum,
//
//	X = m² − x1 − x2,  N = n1 + 2m·(X − x1),  and there 3X² + a = m·N + (X − x1)·(X − x2),
//
// since x³ + ax + b less the square of the line is (x − x1)·(x − x2)·(x − X). A doubling of (X, N) with L = 3X² + a moves
// to N times the denominator, where the point is (X·N², N⁴) and m = L. An addition moves to h = x2 − x1 times it, where
// the points are (x1·h², n1·h³) and (x1·h² + h³, ·), and m = (n2 − n1)/2.
//
// In the chain the state is (X, N, Z, K, E): the last product of L = K·N + E is left to the next step. Each step turns the
// sign. In the note's catalogue these are forms of ladder-start-1m1s, dbl-lagged-4m4s and madd-neg-lagged-9m3s, and the
// table is odd-multiples-63-jac. v is n + H.
const (
	// front384 and behind384 double: s = −2s, and L is the next K. behind384 is left out before an addition.
	front384 = `
	G = N*N
	| L = K*N + E
	| V = -X*G
	| A := L*L
	X = A + 2*V
	| Z = Z*N
	| S ~ X + V
	| N = 2*L*S + G*G`
	behind384 = "E := S*S"
	// after front384: s = −(−2s + (x, v))
	add384 = `
	A = Z*Z
	h = A*x - X
	| B = Z*A
	| C = h*h
	| y = unh(v)
	| r = B*y - N
	| V = -X*C
	| J = h*C
	| Z = Z*h
	| K = half(r)
	| X = K*K + 2*V - J
	| D := J*N
	S ~ X + V
	| N = r*S + D
	| E := S*(S - J)`
	start384 = "N = unh(v); X ~ x; A = F*F; g = (x - A)*(x + A); E = g + g + g"
	end384   = "x ~ X; y = half(N); z = Z*F"

	// The table has points (x, n = 2y) over F, made from a state (X, N, Z, L) with the numerator L.
	first384 = "A = z*z; X ~ x; N = y + y; g = (x - A)*(x + A); L = g + g + g"
	// s = −2s, (x, n) = the former s over the new Z, and o its former ordinate
	keep384 = `
	o ~ N
	G = N*N
	| A := L*L
	x = X*G
	| Z = Z*N
	| n = G*G
	| X = A - 2*x
	S ~ X - x
	N = 2*L*S + n
	L = S*S + L*N`
	// s = −(s − (x, n)), which moves along
	triple384 = `
	h = X - x
	r = N + n
	A = h*h
	m = half(r)
	F = Z*h
	| B = h*A
	| x = x*A
	| n = n*B
	| X = m*m - B - 2*x
	S ~ X - x
	N = r*S - n
	L = S*(S - B) + m*N`
	rescale384 = "a = l*l; x = x*a; | b = a*l; n = n*b"     // to l times the denominator
	powers384  = "g = 2*a*b; u = g*g; | F = F*g; | U = g*u" // of the factor g that joins F
	scale384   = "o ~ n; x = x*u; | n = n*U"
	// c + q and c − q, where t = −x(c), and l brings the former ordinates w of c and o of q to the new denominator
	both384 = `
	s = l*(w - o)
	| r = l*(w + o)
	| xp = s*s + t - x
	| xm = r*r + t - x
	| np = 2*s*(x - xp) - n
	| nm = 2*r*(x - xm) + n`
)

// The frame: the state; other elements; what the routine keeps; spills; the table, its planes and the rows of all
// digits. The table is made in the room of the rows.
const (
	spareAt384, spareEnd384            = 288, 624
	rowAt384, resultAt384, scalarAt384 = 624, 640, 648 // and the doublings left behind the row
	spillsAt384, spillsEnd384          = 656, 1168
	fixedAt384, digitsOf, tableAt384   = 1168, 1408, 1472
	planesAt384, rowsAt384, frame384   = tableAt384 + 32*96, tableAt384 + 64*96, tableAt384 + 128*96
)

// step384 writes lines, out or as calls, whose names lie in the frame, or behind x0, x1, …, one group of names for each.
func step384(f *file, piece, text string, args ...string) {
	m, busy, kinds := &lines384{home: map[string]site{}, haste: 2}, []int{}, map[string]class{"v": withH}
	m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd, m.frame.row = spareAt384, spareEnd384, spillsAt384, spillsEnd384, rowAt384
	var named []string
	for _, l := range formulas(text) {
		named = slices.Concat(named, l.names, l.reads())
	}
	lie := func(base string, at int, names string) {
		for i, name := range strings.Fields(names) {
			if slices.Contains(named, name) {
				m.home[name] = site{base, at + 48*i}
			}
		}
	}
	lie("sp", fixedAt384, "F u U t w")
	if lie("sp", 0, "X N Z L E"); piece == "twice" || piece == "add" || piece == "tangent" { // K takes the place of L, and the entry is that of the row
		delete(m.home, "L")
		lie("sp", 3*48, "K")
		lie("", 0, "x v")
		if kinds["E"] = wide; piece != "add" {
			lie("sp", fixedAt384+48, "S")
			kinds["S"] = loose
		}
	}
	if !slices.Contains(strings.Fields(straight384), piece) {
		spare := steps(spareAt384, 48, 6)
		if piece != "start" && piece != "last" {
			spare = append(spare, steps(planesAt384, 48, 8)...) // free while the table is made
		}
		for i, names := range args {
			lie(fmt.Sprint("x", i), 0, names)
		}
		called384(f, piece, text, m.home, len(args), spare)
		return
	}
	for i, names := range args {
		lie(fmt.Sprint("x", i), 0, names)
		busy = append(busy, i)
	}
	if len(args) > 0 {
		busy = append(busy, 27, 28, 30)
	}
	if slices.ContainsFunc(small384, func(l []string) bool { return l[0] == piece }) {
		m.frame.spareEnd = m.frame.spare // their callers' values lie there
	}
	from := len(records384)
	f.line("Ltimes384_%s:", piece)
	m.write(f, text, kinds, busy...)
	f.line("Ltimes384_%s_end:", piece)
	for i := range records384[from:] {
		records384[from+i].Piece = piece
	}
}

// straight384 names the pieces that are written out: the steps of the chain, and the leaves that all others call.
const straight384 = "twice tangent add mul square plus sub minus half unh raise"

// copied moves bytes from x0 to x1.
func copied(f *file, bytes int) {
	for at := 0; at < bytes; at += 16 {
		f.ops(fmt.Sprintf("ldr q0, [x0, #%d]", at), fmt.Sprintf("str q0, [x1, #%d]", at))
	}
}

// fill writes a small number of so many words.
func fill(f *file, at, n, size int) {
	f.op("mov x9, #%d", n)
	words(f, "st", append([]string{"x9"}, zeros(size-1)...), "sp", at)
}

// The leaves of the table: the lines, and the names behind each argument. The first six call the others.
var leaves384 = append([][]string{{"keep", keep384, "x n", "o"}, {"rescale", rescale384, "x n", "l"},
	{"pair", "r = a*b; | s = c*d", "r", "a", "b", "s", "c", "d"}, {"powers", powers384, "a", "b"},
	{"scale", scale384, "x n", "o"}, {"both", both384, "xp np", "xm nm", "x n", "l", "o"}}, small384...)

// A walk is an address in the frame, and the step from call to call.
type walk struct{ at, by int }

// calls384 calls a leaf n times. Its arguments are taken to lie apart. Only a leaf of one line may write over what it
// reads, since it stores behind all its loads.
func calls384(f *file, n int, name string, args ...walk) {
	leaf := leaves384[slices.IndexFunc(leaves384, func(l []string) bool { return l[0] == name })]
	lines := formulas(leaf[1])
	for i, x := range args {
		point(f, fmt.Sprint("x", i), x.at)
		require(x.at >= tableAt384 || name == "mul" || name == "rescale", "an argument of "+name+" lies among the names of the frame")
		written := slices.ContainsFunc(lines, func(l formulaLine) bool { return slices.Contains(strings.Fields(leaf[2+i]), l.names[0]) })
		for j, y := range args {
			for k := range n * oneIf(written && i != j) {
				from, to := x.at+k*x.by, y.at+k*y.by
				apart := from+48*len(strings.Fields(leaf[2+i])) <= to || to+48*len(strings.Fields(leaf[2+j])) <= from
				require(apart || from == to && len(lines) == 1, "the arguments of "+name+" overlap")
			}
		}
	}
	if n == 1 {
		f.op("bl Ltimes384_%s", name)
		return
	}
	label := fmt.Sprintf("Ltimes384_%s%d", name, n)
	f.op("mov x27, #%d", n)
	f.line("%s:", label)
	f.op("bl Ltimes384_%s", name)
	for i, x := range args {
		if x.by != 0 {
			f.op("%s x%d, x%[2]d, #%d", []string{"sub", "add"}[oneIf(x.by > 0)], i, max(x.by, -x.by))
		}
	}
	f.ops("sub x27, x27, #1", "cbnz x27, "+label)
}

// table384 makes 3P and its doublings c, and then the sums and differences of these with the entries so far.
func table384(f *file) {
	const P, Z, F = rowsAt384, 96, fixedAt384
	const c, o, d = P + 3*48, P + 13*48, P + 17*48                          // five points, four ordinates, twelve differences
	const up, down, old, spare = d + 12*48, d + 24*48, d + 36*48, d + 44*48 // twelve products each, eight ordinates
	t, double := func(i int) int { return tableAt384 + 96*i }, func(j int) int { return c + 96*j }
	once := func(leaf string, args ...int) {
		var still []walk
		for _, at := range args {
			still = append(still, walk{at, 0})
		}
		calls384(f, 1, leaf, still...)
	}
	move := func(to, from, bytes int) {
		point(f, "x0", from)
		point(f, "x1", to)
		copied(f, bytes)
	}
	f.ops("mov x0, x2")
	point(f, "x1", P)
	copied(f, 144)
	step384(f, "first", first384, "x y z")
	fill(f, Z, 1, 6)
	once("keep", t(0), spare)
	point(f, "x0", t(0))
	step384(f, "triple", triple384, "x n")
	f.note("c = 3P, −6P, 12P, −24P and 48P, then these and P over the last Z")
	fill(f, Z, 1, 6)
	calls384(f, 4, "keep", walk{double(0), 96}, walk{o, 48})
	move(double(4), 0, 96)
	for j := 2; j >= 0; j-- {
		once("rescale", double(j), o+48*(j+1))
		once("mul", o+48*j, o+48*j, o+48*(j+1))
	}
	once("rescale", t(0), Z)
	once("mul", F, F, Z)
	move(t(1), double(0), 96)
	for _, j := range []int{1, 3} {
		count := 1 << (j - 1)
		last := 3*count - 1
		f.note("%dP and %dP with the entries below. All points move to F times twice the product of the differences d of x.", 3<<j, 6<<j)
		calls384(f, count, "sub", walk{d, 48}, walk{double(j), 0}, walk{t(0), 96})
		calls384(f, 2*count, "sub", walk{d + 48*count, 48}, walk{double(j + 1), 0}, walk{t(0), 96})
		f.note("up[i] = d[0]·…·d[i] and down[i] = d[i]·…·d[%d]; then d[i] is the product of all others", last)
		move(up, d, 48)
		move(down+48*last, d+48*last, 48)
		calls384(f, last-1, "pair", walk{up + 48, 48}, walk{up, 48}, walk{d + 48, 48}, walk{down + 48*(last-1), -48}, walk{down + 48*last, -48}, walk{d + 48*(last-1), -48})
		once("powers", d, down+48)
		move(d, down+48, 48)
		move(d+48*last, up+48*(last-1), 48)
		if last == 2 {
			once("mul", d+48, up, down+96)
		} else {
			calls384(f, last/2, "pair", walk{d + 48, 96}, walk{up, 96}, walk{down + 96, 96}, walk{d + 96, 96}, walk{up + 48, 96}, walk{down + 144, 96})
			require(last%2 == 1, "products are left")
		}
		calls384(f, 2*count, "scale", walk{t(0), 96}, walk{old, 48})
		for k := j + 2; k < 5; k++ {
			once("scale", double(k), spare)
		}
		for i, sign := range []string{"-", ""} {
			point(f, "x0", double(j+i))
			step384(f, fmt.Sprint("centre", j+i), "t = -x*u; | w ~ "+sign+"n", "x n")
			middle := 3 * count << i
			calls384(f, count<<i, "both", walk{t(middle), 96}, walk{t(middle - 1), -96}, walk{t(0), 96}, walk{d + 48*count*i, 48}, walk{old, 48})
		}
	}
	once("mul", F, F, P+96)
	calls384(f, 32, "raise", walk{t(0) + 48, 96}, walk{t(0) + 48, 96})
	f.line("Ltimes384_raised:")
	f.note("plane b has byte b of all entries")
	point(f, "{row}", tableAt384)
	point(f, "{table}", planesAt384)
	f.op("mov {left}, #6")
	planes32(f, "Ltimes384_planes", 96, func(_, _ int) {})
}

// digits384 writes byte i as (d_i + 63)/2, which are bits 6i + 1 to 6i + 6 of K + 2^384, and leaves all ones in flip if
// the result is to be negated.
func digits384(f *file) {
	k, n, order := xs(8, 6), xs(14, 6), elliptic.P384().Params().N.Bits()
	f.op("ldr x1, [sp, #%d]", scalarAt384)
	words(f, "ld", k, "x1", 0)
	for i, r := range n {
		for at, op := 0, "movz"; at < 64; at, op = at+16, "movk" {
			f.op("%s %s, #%#x, lsl #%d", op, r, order[i]>>at&0xffff, at)
		}
	}
	oddOf(f, k, n, xs(21, 6))
	f.note("n − 102 becomes n + 102, in the lowest word")
	oneException384(order)
	f.op("sub %s, %[1]s, #%d", n[0], exceptional384)
	for i := range k {
		f.op("eor %s, %[1]s, %s", n[i], k[i])
	}
	for _, r := range n[1:] {
		f.op("orr %s, %[1]s, %s", n[0], r)
	}
	f.ops("subs xzr, "+n[0]+", #0", "csinv {flip}, {flip}, {flip}, ne", fmt.Sprint("mov x1, #", 2*exceptional384), "csel x1, xzr, x1, ne", "add x8, x8, x1")
	halved384(f, k)
	f.line("Ltimes384_bytes:")
	for g := range 8 {
		cutLimb(f, "x1", k, 48, g)
		f.op("and x2, x1, #63")
		for i := 1; i < 8; i++ {
			f.ops(fmt.Sprintf("ubfx x3, x1, #%d, #6", 6*i), fmt.Sprintf("orr x2, x2, x3, lsl #%d", 8*i))
		}
		f.op("str x2, [sp, #%d]", digitsOf+8*g)
	}
	f.note("the look-ups would leave the scalar in these registers, where a signal finds it whole")
	forget(f, xs(8, 18)...)
}

// halved384 makes (K + 2^384)/2 of K.
func halved384(f *file, k []string) {
	for i := range 5 {
		f.op("extr %s, %s, %[1]s, #1", k[i], k[i+1])
	}
	f.ops(fmt.Sprintf("lsr %s, %[1]s, #1", k[5]), fmt.Sprintf("orr %s, %[1]s, #0x8000000000000000", k[5]))
}

// entries384 gives each digit its entry, sixteen at a time. The ordinate is complemented for a negative digit, and again
// under flip and where the steps have turned the sign: for even i, and for the first entry, which is not added.
func entries384(f *file) {
	f.ops("dup v20.16b, {w:flip}", "movi v21.8h, #255", "eor v20.16b, v20.16b, v21.16b", "movi v21.16b, #32", "movi v22.16b, #31")
	point(f, "{row}", rowsAt384)
	for g := range 4 {
		if g == 3 {
			f.op("ins v20.b[15], v20.b[14]")
		}
		f.ops(fmt.Sprintf("ldr q17, [sp, #%d]", digitsOf+16*g), "cmtst v18.16b, v17.16b, v21.16b", "not v18.16b, v18.16b",
			"eor v17.16b, v17.16b, v18.16b", "and {index}.16b, v17.16b, v22.16b")
		point(f, "{table}", planesAt384)
		f.ops("movi {minus}.16b, #0", "bl Ltimes384_look", "eor {minus}.16b, v18.16b, v20.16b", "bl Ltimes384_look", "add {row}, {row}, #1440 // behind the sixteen rows")
	}
}

// look384 reads the planes of an element, whole, for sixteen digits.
func look384(f *file) {
	f.line("Ltimes384_look:")
	f.op("mov {left}, #3")
	lookUp32(f, "Ltimes384_piece", 96, func(_, r int) { f.op("eor %s, %[1]s, {minus}.16b", v16(r)) })
	f.op("ret")
}

func times384A64(f *file) {
	const name = "Lfastp384_core_mul_a64_v2"
	unit(f, "mem=sp flip=x7 row=x0 table=x1 left=x3 index=v19 minus=v23",
		"R = [k]P for 1 ≤ k ≤ n − 1 and P on the curve, as f(R, k, P): Jacobian, in six words, at most p.")
	f.line("\t.p2align 6\n%s_from:\n%[1]s:", name)
	openFrame(f, name, frame384)
	f.ops(fmt.Sprintf("str x0, [sp, #%d]", resultAt384), fmt.Sprintf("str x1, [sp, #%d]", scalarAt384))
	table384(f)
	f.line("Ltimes384_digits:")
	digits384(f)
	f.line("Ltimes384_rows:")
	entries384(f)
	f.line("Ltimes384_chain:")
	point(f, "x0", rowsAt384+63*96)
	f.op("str x0, [sp, #%d]", rowAt384)
	fill(f, 96, 1, 12) // Z = 1, K = 0, and E has six words
	fill(f, 240, 0, 5)
	f.ops("eor x9, x9, #0x5555555555555555", "str x9, [sp, #280]") // see settle
	step384(f, "start", start384, "x v")
	f.line("Ltimes384_window:")
	f.ops(fmt.Sprintf("ldr x0, [sp, #%d]", rowAt384), "sub x0, x0, #96", "mov x1, #6", fmt.Sprintf("str x0, [sp, #%d]", rowAt384))
	f.ops(fmt.Sprintf("str x1, [sp, #%d]", rowAt384+8), "b Ltimes384_twice")
	f.line("\t.p2align 5\nLtimes384_double:")
	f.op("str x1, [sp, #%d]", rowAt384+8)
	step384(f, "tangent", behind384)
	step384(f, "twice", withNames(front384, "L", "K"))
	f.ops(fmt.Sprintf("ldr x1, [sp, #%d]", rowAt384+8), "sub x1, x1, #1", "cbnz x1, Ltimes384_double")
	step384(f, "add", add384)
	point(f, "x1", rowsAt384)
	f.ops(fmt.Sprintf("ldr x0, [sp, #%d]", rowAt384), "sub x0, x0, x1", "cbnz x0, Ltimes384_window", fmt.Sprintf("ldr x0, [sp, #%d]", resultAt384))
	step384(f, "last", end384, "x y z")
	f.op("b Ltimes384_end")
	for _, leaf := range leaves384 {
		if slices.Contains(strings.Fields(straight384), leaf[0]) {
			step384(f, leaf[0], leaf[1], leaf[2:]...)
			f.op("ret")
			continue
		}
		f.line("Ltimes384_%s:", leaf[0])
		f.op("mov x28, x30")
		step384(f, leaf[0]+"_calls", leaf[1], leaf[2:]...)
		f.ops("mov x30, x28", "ret")
	}
	look384(f)
	f.line("Ltimes384_end:")
	closeFrame(f, frame384)
	f.line("%s_to:", name)
	if to := os.Getenv("LINES384"); to != "" { // for the proofs
		text, _ := json.MarshalIndent(records384, "", " ")
		require(os.WriteFile(to, text, 0o644) == nil, "cannot write "+to)
	}
}
