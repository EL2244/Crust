package main

import (
	"fmt"
	"slices"
	"strings"
)

// P-384 in general registers, on the elements of p384.go: residues below p in six words. Nothing is spilled. acc collects
// a product and holds the first operand of a sum, whose second is in its upper half. With R0 to R3 for addresses and a
// count no register is left, so loops park what else has to outlast a call in F0 to F2. A linker may overwrite R16 and
// R17 in a call or jump to another function: neither is live there.
var (
	acc  = strings.Fields("R4 R5 R6 R7 R8 R9 R10 R11 R12 R13 R14 R15")
	limb = strings.Fields("R19 R20 R21 R22 R23 R24") // one factor
	by   = strings.Fields("R16 R17")                 // words of the other
	part = strings.Fields("R25 R26")                 // halves of products
)

// chain sets to[i] = x[i] ± y[i] along the carry.
func chain(first, next string, to, x, y []string) {
	for i := range to {
		line("%s %s, %s, %s", first, y[i], x[i], to[i])
		first = next
	}
}

func loadSix(to []string, at int, base string) {
	for i := 0; i < 6; i += 2 {
		line("LDP %d(%s), (%s, %s)", at+8*i, base, to[i], to[i+1])
	}
}

func storeSix(at int, base string) {
	for i := 0; i < 6; i += 2 {
		line("STP (%s, %s), %d(%s)", acc[i], acc[i+1], at+8*i, base)
	}
}

// row adds limb[j]·y, for j ≥ from, to t from word j on: the low halves in one chain of carries, the high halves in
// another (element384.mul splits by even and odd words). It sets t[6], and if fresh it sets the words that it would add
// to. The sum fits, so no carry leaves t[6].
func row(t []string, y string, from int, fresh bool) {
	halves := func(mul string, up, to int) {
		for j, add := from, "ADDS"; j < to; j, add = j+1, "ADCS" {
			line("%s %s, %s, %s", mul, y, limb[j], part[j%2])
			line("%s %s, %s, %[3]s", add, part[j%2], t[j+up])
		}
		line("ADC ZR, %s, %[1]s", t[6])
	}
	line("UMULH %s, %s, %s", y, limb[5], t[6])
	for j := from; j < 6 && fresh; j++ {
		line("MUL %s, %s, %s", y, limb[j], t[j])
	}
	if !fresh {
		halves("MUL", 0, 6)
	}
	if from < 5 {
		halves("UMULH", 1, 5)
	}
}

// fold is fold384 on t[0] to t[8], chain for chain. Its e and then f are in limb[0] to limb[3], top in limb[4]; limb[5]
// is spared. It leaves the carry in the flag. bias wants h3 to be ZR.
func fold(t []string, h3 string, bias bool) {
	h, e := t[6:9], limb
	chain("ADDS", "ADCS", t[:5], t, []string{h[0], h[1], h[2], h[1], h[2]})
	line("ADC ZR, %s, %s", h3, e[4])
	line("LSL $32, %s, %s", h[0], e[0])
	for i, above := range []string{h[1], h[2], h3} {
		line("EXTR $32, %s, %s, %s", h[i], above, e[i+1])
	}
	chain("SUBS", "SBCS", []string{t[0], e[0], e[1], e[2], e[3]}, []string{t[0], e[0], e[1], e[2], e[3]}, []string{e[0], e[1], e[2], e[3], "ZR"})
	if bias {
		h3 = h[1] // free by now
		line("MOVD $1, %s", h3)
	}
	chain("ADDS", "ADCS", e[1:4], e[1:], []string{h[0], h3, "ZR"})
	chain("ADDS", "ADCS", t[1:6], t[1:], e)
}

// addP adds p to acc if the carry is clear, as it is after a subtraction that borrows. The words of p are shifts of the
// mask, as in element384.addP.
func addP() {
	e := limb
	line("// plus p if the carry is clear")
	asm(`
		SBC ZR, ZR, {mask}
		LSR $32, {mask}, {p0}
		LSL $32, {mask}, {p1}
		LSL $1, {mask}, {p2}`, "mask", e[0], "p0", e[1], "p1", e[2], "p2", e[3])
	chain("ADDS", "ADCS", acc[:6], acc, []string{e[1], e[2], e[3], e[0], e[0], e[0]})
}

func subroutine(name, doc string) {
	fmt.Fprintf(&out, "\n// %s\nTEXT %s<>(SB), NOSPLIT|NOFRAME, $0\n", doc, name)
}

const wordsHead = `
// P-384 in whole words (_asm/arm64/words.go). The subroutines leave their result in R4 to R9, keep R0 to R3 and F0 to F2,
// and may change R4 to R17, R19 to R26 and the flags. A row adds a word times an element: the low halves in one chain of
// carries, the high halves in another.
`

// arithmetic writes the subroutines. They leave their result in acc, those that multiply also at R0, and keep R0 to R3.
// reduce is the end of element384.mul.
func arithmetic() {
	out.WriteString(wordsHead)
	subroutine("reduce", "Any twelve words in R4 to R15 modulo p go to R4 to R9 and to the address in R0, as in element384.mul.")
	line("// words 9 to 11 times δ go into words 3 to 8, with 2^384 added")
	fold(acc[3:], "ZR", true)
	line("ADC ZR, ZR, %s", limb[5])
	line("// words 6 to 8 and the carry in R24 times δ go into words 0 to 5")
	line("// this makes v + δ < 2^384 + 2^322 for a residue v < 2p, and carries if v ≥ p")
	fold(acc, limb[5], false)
	addP()
	storeSix(0, "R0")
	line("RET")

	for _, name := range []string{"mul", "mulAdd"} {
		subroutine(name, map[string]string{
			"mul":    "The product of the elements at R1 and R2 goes to R0. This is its first row.",
			"mulAdd": "As mul, plus the element in R4 to R9. The sum fits in twelve words.",
		}[name])
		loadSix(limb, 0, "R1")
		line("MOVD (R2), %s", by[0])
		row(acc, by[0], 0, name == "mul")
		line("JMP rows<>(SB)")
	}
	subroutine("rows", "The other rows of mul and mulAdd, which leave the element at R1 in R19 to R24 and the first row in R4 to R10.")
	line("MOVD 8(R2), %s", by[1])
	for i := 1; i < 6; i++ {
		line("// row %d", i)
		if i%2 == 0 {
			line("LDP %d(R2), (%s, %s)", 8*i, by[0], by[1])
		}
		row(acc[i:], by[i%2], 0, false)
	}
	line("JMP reduce<>(SB)")

	subroutine("sqr", "The square of the element at R1 goes to R0.")
	loadSix(limb, 0, "R1")
	line("// the products of different words")
	for i := range 5 {
		row(acc[i:], limb[i], i+1, i == 0)
	}
	line("// doubled")
	line("LSR $63, %s, %s", acc[10], acc[11])
	for i := 10; i > 1; i-- {
		line("EXTR $63, %s, %s, %[2]s", acc[i-1], acc[i])
	}
	line("LSL $1, %s", acc[1])
	line("// plus the squares of the words")
	line("MUL %s, %[1]s, %s", limb[0], acc[0])
	for i, add := 1, "ADDS"; i < 12; i, add = i+1, "ADCS" {
		line("%s %s, %[2]s, %s", []string{"MUL", "UMULH"}[i%2], limb[i/2], part[i%2])
		line("%s %s, %s, %[3]s", add, part[i%2], acc[i])
	}
	line("JMP reduce<>(SB)")

	subroutine("add", "The sum of the elements in R4 to R9 and in R10 to R15 goes to R4 to R9.")
	chain("ADDS", "ADCS", acc[:6], acc, acc[6:])
	line("ADC ZR, ZR, %s", part[0])
	line("// less p")
	for i, word := range []string{"0xffffffff", "0xffffffff00000000", "-2", "-1"} {
		line("MOVD $%s, %s", word, limb[i])
	}
	chain("SUBS", "SBCS", append(acc[:6:6], "ZR"), append(acc[:6:6], part[0]), []string{limb[0], limb[1], limb[2], limb[3], limb[3], limb[3], "ZR"})
	addP()
	line("RET")

	subroutine("sub", "As add, for the difference.")
	chain("SUBS", "SBCS", acc[:6], acc, acc[6:])
	addP()
	line("RET")
}

// walk writes assignments to names, which lie 48 bytes apart, the seventh at R3 so that all are within reach of LDP's
// offsets (−512 to 504). The column's x and y are at the addresses in F1 and F2. An assignment has a product, or a product
// plus a name in brackets, or a name, and then names to add or to subtract. A product is stored before these names are
// read, so hh = h·h + hh makes 2h².
func walk(names string, program ...string) {
	at := func(name string) int { return 48 * (place(strings.Fields(names), name) - 6) }
	point := func(r, name string) {
		if from := strings.Index("xy", name); from >= 0 {
			line("FMOVD F%d, %s", 1+from, r)
		} else {
			line("ADD $%d, R3, %s", at(name), r)
		}
	}
	load := func(to []string, name string) { loadSix(to, at(name), "R3") }
	var places []string
	for _, name := range strings.Fields(names) {
		places = append(places, fmt.Sprint(name, " ", at(name)))
	}
	line("// places from R3: %s", strings.Join(places, ", "))
	for _, text := range program {
		line("// %s", text)
		f := strings.Fields(text)
		to, rest, call := f[0], f[3:], "mul"
		a, b, product := strings.Cut(strings.TrimPrefix(f[2], "("), "·")
		if f[2][0] == '(' {
			load(acc, strings.TrimSuffix(f[4], ")"))
			rest, call = f[5:], "mulAdd"
		}
		if !product && len(rest) == 0 {
			panic("nothing to compute in " + text)
		} else if !product {
			load(acc, a)
		} else {
			point("R0", to)
			if point("R1", a); a == b {
				call = "sqr"
			} else {
				point("R2", b)
			}
			line("CALL %s<>(SB)", call)
		}
		for sum := range slices.Chunk(rest, 2) {
			load(acc[6:], sum[1])
			line("CALL %s<>(SB)", map[string]string{"+": "add", "-": "sub"}[sum[0]])
		}
		if len(rest) > 0 {
			storeSix(at(to), "R3")
		}
	}
}

func words384() {
	arithmetic()

	caller("mulWords", "d, a, b *element384, n, period int")
	asm(`
		LDP   d+0(FP), ({d}, {a})
		LDP   b+16(FP), ({b}, R3)
		MOVD  period+32(FP), R4
		MOVD  $48, R5
		MADD  R4, {b}, R5, R4
		// no general register is free across the call
		FMOVD {b}, F0 // b starts again from here
		FMOVD R4, F1 // where it reaches this
		turn:
		CALL  mul<>(SB)
		ADD   $48, {d}
		ADD   $48, {a}
		ADD   $48, {b}
		FMOVD F0, R4
		FMOVD F1, R5
		CMP   R5, {b}
		CSEL  EQ, R4, {b}, {b}
		SUB   $1, R3
		CBNZ  R3, turn
		RET`)

	caller("sqrWords", "d, a *element384, n int")
	asm(`
		LDP  d+0(FP), ({d}, {a})
		MOVD n+16(FP), R3
		turn:
		CALL sqr<>(SB)
		ADD  $48, {d}
		ADD  $48, {a}
		SUB  $1, R3
		CBNZ R3, turn
		RET`)

	for _, name := range []string{"add", "sub"} {
		caller(name+"Words", "d, a, b *element384, n int")
		asm(`
			LDP d+0(FP), ({d}, {a})
			LDP b+16(FP), ({b}, R3)
			turn:`)
		loadSix(acc, 0, "R1")
		loadSix(acc[6:], 0, "R2")
		line("CALL %s<>(SB)", name)
		storeSix(0, "R0")
		asm(`
			ADD  $48, {d}
			ADD  $48, {a}
			ADD  $48, {b}
			SUB  $1, R3
			CBNZ R3, turn
			RET`)
	}

	caller("doubleWords", "s *element384, n int")
	asm(`
		// frame.double in comb.go, with s, eta and tt for σ, η and t². The formula's F is written over w.
		LDP   s+0(FP), (R3, R0)
		ADD   $288, R3
		turn:
		FMOVD R0, F0 // the turns left`)
	walk("w e G tt s eta t H", "w = H - s", "e = w - t", "tt = t·t", "G = s·e", "w = w·w", "e = e·e", "w = G - w",
		"s = G·e", "H = tt·w", "t = w·w", "eta = eta·w")
	asm(`
		FMOVD F0, R0
		SUB   $1, R0
		CBNZ  R0, turn
		RET`)

	caller("stepsWords", "s, x, y *element384, n int")
	asm(`
		// frame.steps in comb.go, from the last column to the first. Brackets mark mulAdd. A product is stored before the
		// names after it are read, so hh = h·h + hh makes 2h².
		LDP   s+0(FP), (R3, R1)
		LDP   y+16(FP), (R2, R0)
		ADD   $288, R3
		MOVD  $48, R4
		MADD  R0, R1, R4, R1
		MADD  R0, R2, R4, R2
		turn:
		SUB   $48, R1
		SUB   $48, R2
		FMOVD R0, F0 // the turns left
		FMOVD R1, F1 // x
		FMOVD R2, F2 // y`)
	walk("X Y z e h m hh E EE EEE d k j",
		"h = x·z - X", "m = y·e - Y", "Y = Y + Y", "hh = h·h + hh", "k = X + X + X + h", "d = Y·h", "k = k·hh",
		"E = m·m - k - k", "j = d·hh", "EE = E·E", "k = (m·E + j)", "EEE = EE·E", "z = z·EE", "j = j + k", "k = k + k",
		"j = (j·Y + EE)", "e = e·EEE", "d = d·k", "j = j·k", "Y = y·e", "X = (x·z + d)", "Y = j - Y")
	asm(`
		FMOVD F0, R0
		FMOVD F1, R1
		FMOVD F2, R2
		SUB   $1, R0
		CBNZ  R0, turn
		RET`)
}
