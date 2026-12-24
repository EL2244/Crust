package main

import (
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// An element of P-384 is a residue below p in six words, and all units keep it so. There are no other ranges to follow.

// inwards is elements for P-384, whose words are loaded one by one: it takes n ≥ 1 elements from both ends in turn
// (x86.go). CX, which body keeps, has the distance to the next; DI and SI move by it, and move adds it to any other
// pointer. The distances are n − 1, −(n − 2), n − 3, … elements, and the loop ends at zero, by the flags of NEG.
func inwards(f *file, body, move func()) {
	f.IMUL3Q(imm8(48), RCX, RCX)
	f.SUBQ(imm8(48), RCX)
	f.label("element")
	body()
	f.note("from both ends in turn, so that the loads have no constant stride (gen/x86.go); ends by the flags of neg")
	f.ADDQ(RCX, RDI)
	f.ADDQ(RCX, RSI)
	move()
	f.NEGQ(RCX)
	f.LEAQ(byteAt(48, RCX), RAX)
	f.LEAQ(byteAt(-48, RCX), RCX)
	f.CMOVQMI(RAX, RCX)
	f.JNE(f.to("element"))
	f.RET()
}

// carries writes to[i] op= from[i], with the first instruction for i = 0 and the second, which takes the carry, after it.
func carries[T, F Op](first, next func(from, to Op), to []T, from []F) {
	for i := range to {
		first(from[i], to[i])
		first = next
	}
}

func copyWords[T, F Op](f *file, to []T, from []F) { carries(f.MOVQ, f.MOVQ, to, from) }

// goNames lists registers by the names of Go's assembler, as the contracts do.
func goNames(list []GPPhysical) string {
	var names []string
	for _, r := range list {
		names = append(names, r.Asm())
	}
	return strings.Join(names, " ")
}

// six names the words of an element.
func six(base Register) (w []Op) {
	for i := range 6 {
		w = append(w, at(i, base))
	}
	return w
}

// plusP adds p to the registers w if mask is all ones, and stores them at DI, as add_p in c/p384.c. It changes AX and BX.
func plusP(f *file, w []GPPhysical, mask GPPhysical) {
	f.note("plus p under the mask in %s", mask.Asm())
	f.MOVL(mask.As32(), EAX)
	f.MOVQ(mask, RBX)
	f.SHLQ(imm8(32), RBX)
	f.ADDQ(RAX, w[0])
	f.LEAQ(ptr(mask).Idx(mask, 1), RAX) // keeps the carry
	carries(f.ADCQ, f.ADCQ, w[1:], []Op{RBX, RAX, mask, mask, mask})
	copyWords(f, six(RDI), w)
}

// A product has twelve words. Words 0 to 2 wait in the scratch, and the others in these registers.
var product384 = []GPPhysical{3: RBP, RCX, R15, R8, R9, R10, R11, R12, R13}

// fold is fold in c/p384.c, for the six words t and the three words h above them, of which it overwrites two. The first has
// h3 = 0 and the bias, the second h3 in SI. Both leave their carry there. It is 0 or 1: δ = 2^384 − p is below 2^129 and
// h below 2^193, so a fold adds less than 2^323 to six words. SHLQ with three operands is shld, which is not on Intel's
// list of instructions in constant time (README, Security claims).
func fold(f *file, t, h []GPPhysical, first bool) {
	h3, top, e := RSI, RDX, []GPPhysical{RAX, h[1], h[2], RBX}
	f.note("fold %s into %s: h, and the top of y²·h", goNames(h), goNames(t))
	carries(f.ADDQ, f.ADCQ, t[:5], []Op{h[0], h[1], h[2], h[1], h[2]})
	if first {
		f.MOVL(I32(0), top.As32())
		f.ADCQ(imm8(0), top)
		f.note("the top word of e = 2^32·h")
		f.MOVQ(h[2], e[3])
		f.SHRQ(imm8(32), e[3])
		f.note("h3 is 0, and the bias 1 at word 6: 2^384")
		f.MOVL(I32(1), h3.As32())
	} else {
		f.MOVQ(h3, top)
		f.ADCQ(imm8(0), top)
		f.note("the top word of e = 2^32·h")
		f.MOVQ(h3, e[3])
		f.SHLQ(imm8(32), h[2], e[3])
	}
	f.note("the other words: e is in %s", goNames(e))
	f.SHLQ(imm8(32), h[1], e[2])
	f.SHLQ(imm8(32), h[0], e[1])
	f.MOVQ(h[0], e[0])
	f.SHLQ(imm8(32), e[0])
	f.note("(y − 1)·e: e0 off word 0, the rest in e for words 1 to 4; the whole is not negative")
	carries(f.SUBQ, f.SBBQ, []Op{t[0], e[0], e[1], e[2], e[3]}, []Op{e[0], e[1], e[2], e[3], imm8(0)})
	f.note("the rest of y²·h and of h")
	carries(f.ADDQ, f.ADCQ, e[1:], []Op{h[0], h3, imm8(0)})
	f.note("all to the six words, the carry to SI")
	carries(f.ADDQ, f.ADCQ, t[1:], []Op{e[0], e[1], e[2], e[3], top})
	f.MOVL(I32(0), h3.As32())
	f.ADCQ(imm8(0), h3)
}

// row384 adds DX times the words at SI from number from on to the words w from number start on, or starts them with it.
// The row is summed on one flag, and added on the other. High halves wait in turn in BX and in the row's top word,
// where the last one stays.
func row384(f *file, w []GPPhysical, start, from int, first bool) {
	word := func(j int) GPPhysical { return w[start+j-from] } // takes the low half of product j
	high := func(j int) GPPhysical { return []GPPhysical{RBX, word(6)}[j%2] }
	used := map[ID]bool{}
	for _, r := range slices.Concat(w[start:start+7-from], []GPPhysical{RAX, RBX, RDX, RSI, RDI}) {
		require(!used[r.ID()], "a register is used twice in a row")
		used[r.ID()] = true
	}
	f.note("DX times words %d to 5 at SI, to words %d to %d in %s", from, start, start+6-from, goNames(w[start:start+7-from]))
	f.XORL(EAX, EAX) // and the flags
	for j := from; j < 6; j++ {
		x := at(j, RSI)
		switch {
		case first && j == from:
			f.MULXQ(x, word(j), word(j+1))
		case first:
			f.MULXQ(x, RAX, word(j+1))
			f.ADCXQ(RAX, word(j))
		case j == from:
			f.MULXQ(x, RAX, high(j))
			f.ADOXQ(RAX, word(j))
		default:
			f.MULXQ(x, RAX, high(j))
			f.ADCXQ(high(j-1), RAX)
			f.ADOXQ(RAX, word(j))
		}
	}
	f.MOVL(I32(0), EAX)
	f.ADCXQ(RAX, word(6))
	if !first {
		f.ADOXQ(RAX, word(6))
	}
}

func products384x(f *file) {
	f.begin("square384x", "The square of the element at SI, to DI. As sqr in c/p384.c. Registers as in product384x.")
	w := slices.Clone(product384)
	w[1], w[2] = w[10], w[11] // until the first row has ended
	f.timed(f.unit, nil, func() {
		for i := range 5 {
			f.MOVQ(at(i, RSI), RDX)
			row384(f, w, 2*i+1, i+1, i == 0)
			if i == 0 {
				copyWords(f, []Mem{scratch(1), scratch(2)}, w[1:3])
			}
		}
		f.note("twice these rows on one flag, the squares of the words on the other")
		spare := w[11]
		f.XORL(spare.As32(), spare.As32())
		for k := range 12 {
			half := RBX
			if k%2 == 0 {
				f.MOVQ(at(k/2, RSI), RDX)
				f.MULXQ(RDX, RAX, RBX)
				half = RAX
			}
			switch {
			case k == 0:
				f.MOVQ(half, scratch(k))
			case k < 3:
				f.MOVQ(scratch(k), spare)
				f.ADCXQ(spare, spare)
				f.ADOXQ(half, spare)
				f.MOVQ(spare, scratch(k))
			default:
				if k == 11 {
					f.MOVL(I32(0), w[k].As32())
				}
				f.ADCXQ(w[k], w[k])
				f.ADOXQ(half, w[k])
			}
		}
	})
	f.JMP(unitAt("folds384x"))

	f.begin("product384x", "The product of the elements at SI and BP, to DI. As mul in c/p384.c. It runs on into folds384x.",
		"Keeps only DI, R14, SP and the vector registers; R15 is lost. A row is summed with adcx",
		"and added with adox; low words go to the scratch as they are done.")
	w = slices.Concat(product384[8:], product384[4:]) // the words 0 to 3 are stored before 8 to 11 begin, and BP is taken
	f.timed(f.unit, nil, func() {
		for i := range 6 {
			f.MOVQ(at(i, RBP), RDX)
			row384(f, w, i, 0, i == 0)
			if i < 4 {
				f.MOVQ(w[i], scratch(i))
			}
		}
		f.MOVQ(scratch(3), product384[3])
	})

	f.begin("folds384x", "Reduces a product to DI. As reduce and fold in c/p384.c, with y = 2^64 and h·δ = h + y²·h + (y − 1)·2^32·h.",
		"Words 0 to 2 are in the scratch, 3 to 11 in "+goNames(product384[3:])+".", "The first fold adds to words 3 to 8, the second to words 0 to 5.")
	w = product384
	f.timed(f.unit, nil, func() {
		fold(f, w[3:9], w[9:], true)
		low := slices.Concat(w[9:], w[3:6]) // the registers of words 9 to 11 are free now
		copyWords(f, low[:3], []Mem{scratch(0), scratch(1), scratch(2)})
		fold(f, low, w[6:9], false)
		f.note("without a carry the words hold the result plus δ, which p takes off modulo 2^384")
		f.DECQ(RSI)
		plusP(f, low, RSI)
	})
	f.RET()

	for _, u := range [][3]string{{"mul384x", "product384x", mulDoc}, {"SQR384x", "square384x", sqrDoc}} {
		f.begin(u[0], u[2], "Pointers, the count and R15 wait in vector registers during a product.")
		moves, keptPC, keptA, keptB, keptN := X1, X2, X4, X5, X6
		f.NEGQ(RBX)
		f.VMOVQ(RBX, moves)
		f.VMOVQ(R15, keptPC)
		f.MOVQ(RDX, RBP)
		inwards(f, func() {
			f.VMOVQ(RSI, keptA)
			f.VMOVQ(RBP, keptB)
			f.VMOVQ(RCX, keptN)
			f.CALL(unitAt(u[1]))
			f.VMOVQ(keptA, RSI)
			f.VMOVQ(keptB, RBP)
			f.VMOVQ(keptN, RCX)
			f.VMOVQ(keptPC, R15)
		}, func() {
			f.VMOVQ(moves, RBX)
			f.ANDQ(RCX, RBX)
			f.ADDQ(RBX, RBP)
		})
	}
}

func sums384x(f *file) {
	w := []GPPhysical{R8, R9, R10, R11, R12, R13}
	f.begin("plus384x", "The sum of the elements at SI and DX, to DI. Keeps these and CX. As add in c/p384.c.")
	f.XORL(EBP, EBP)
	copyWords(f, w, six(RSI))
	carries(f.ADDQ, f.ADCQ, append(w, RBP), append(six(RDX), imm8(0)))
	f.note("minus p")
	carries(f.SUBQ, f.SBBQ, w, []Op{word(1<<32 - 1), word(1<<64 - 1<<32), I32(-2), I32(-1), I32(-1), I32(-1)})
	f.JMP(unitAt("minus384x_borrowed"))
	f.begin("minus384x", "The same for the difference. As sub in c/p384.c. plus384x ends here, from the label borrowed on.")
	f.XORL(EBP, EBP)
	copyWords(f, w, six(RSI))
	carries(f.SUBQ, f.SBBQ, w, six(RDX))
	f.label("borrowed")
	f.note("0 or −1: a sum that carried has also borrowed")
	f.SBBQ(imm8(0), RBP)
	plusP(f, w, RBP)
	f.RET()
	for _, u := range [][2]string{{"ADD", "plus384x"}, {"SUB", "minus384x"}} {
		f.begin(u[0]+"384x", u[0]+".")
		inwards(f, func() { f.CALL(unitAt(u[1])) }, func() { f.ADDQ(RCX, RDX) })
	}
}

// A formula384x has a line (formula.go) for each call, and names the elements at d. The elements of state and those that turn
// writes have a value when a turn begins.
type formula384x struct{ places, state, given, lines string }

// check stops the generator unless the state begins at element first, the places are within room, and each line
// reads values that it has.
func (m formula384x) check(first, room int) {
	places, state := strings.Fields(m.places), strings.Fields(m.state)
	require(len(places) <= room && slices.Equal(places[first:], state), "the places of the state")
	known := append(state, strings.Fields(m.given)...)
	for _, l := range formulas(m.lines) {
		call384x(l)
		for _, name := range l.reads() {
			require(slices.Contains(known, name), "read before it is written: "+l.text)
		}
		known = append(known, l.names...)
	}
}

// call384x gives the unit for a line, which is a sum, a difference or a product of two names.
func call384x(l formulaLine) (unit, a, b string) {
	l.knows()
	t, names := l.terms(0), l.reads()
	plain := func(s []monomial) bool { return len(s) == 1 && s[0].c == 1 && s[0].call == "" && s[0].a == nil }
	require(l.sign == "=" && len(l.names) == 1 && len(names) == 2, "not one call: "+l.text)
	switch {
	case len(t) == 1 && t[0].c == 1 && plain(t[0].a) && plain(t[0].b):
		unit = []string{"product384x", "square384x"}[oneIf(names[0] == names[1])]
	case len(t) == 2 && plain(t[:1]) && t[1].call == "" && t[1].c*t[1].c == 1:
		unit = []string{"plus384x", "minus384x"}[oneIf(t[1].c < 0)]
	}
	require(unit != "", "not one call: "+l.text)
	return unit, names[0], names[1]
}

// loop384x runs a formula CX times on the elements at DI. Each line is a call, without the machine's decoding and
// loops. turn runs first in each turn, with the elements at CX.
func loop384x(f *file, m formula384x, turn func()) {
	base, count, keptPC := X14, X15, X13
	f.note("from CX on, 48 bytes each: %s", m.places)
	f.VMOVQ(RDI, base)
	f.VMOVQ(R15, keptPC)
	f.label("loop")
	f.VMOVQ(RCX, count)
	f.VMOVQ(base, RCX)
	turn()
	element := func(name string, to Register) {
		i := slices.Index(strings.Fields(m.places), name)
		if i < 0 {
			panic(name + " has no place")
		}
		f.LEAQ(at(6*i, RCX), to)
	}
	for _, l := range formulas(m.lines) {
		unit, a, b := call384x(l)
		f.note("%s", l.text)
		element(l.names[0], RDI)
		element(a, RSI)
		if to := map[string]Register{"plus384x": RDX, "minus384x": RDX, "product384x": RBP}[unit]; to != nil {
			element(b, to)
		}
		f.CALL(unitAt(unit))
		if unit == "product384x" || unit == "square384x" {
			f.VMOVQ(base, RCX)
		}
	}
	f.VMOVQ(count, RCX)
	f.DECQ(RCX)
	f.JNE(f.to("loop"))
	f.VMOVQ(keptPC, R15)
	f.RET()
}

// As in c/formulas.c, a name is a place and takes one value after the other. A test compares these with rounds.go.
var twice384x = formula384x{"e G u tt s eta t H", "s eta t H", "", `
	u = H - s
	e = u - t
	tt = t*t
	G = s*e
	u = u*u
	e = e*e
	u = G - u
	s = e*G
	H = tt*u
	t = u*u
	eta = eta*u`}
var step384x = formula384x{"x n m v h H N r I E EE d j k _ z e X w b", "z e X w b", "x n m v", `
	N = m*e
	h = b - X
	H = b + X
	H = H + X
	I = h*h
	r = n*e
	N = w - N
	I = I + I
	r = r - N
	N = N + N
	H = H*I
	d = N*h
	E = r*r
	E = E - H
	E = E - H
	j = d*I
	k = r*E
	EE = E*E
	k = k + j
	j = j + k
	k = k + k
	j = j*N
	z = z*EE
	j = j + EE
	d = k*d
	E = E*EE
	X = x*z
	w = k*j
	b = v*z
	e = e*E
	X = X + d`}

func loops384x(f *file) {
	f.begin("TWICE384x", "TWICE. As fastp_plane_double in c/formulas.c.")
	twice384x.check(placeOf(places(twiceRounds), "s"), twiceRoom)
	loop384x(f, twice384x, func() {})

	f.begin("STEP384x", "STEP. As fastp_step in c/formulas.c, with its names, but N is doubled once for d and j, and 2I·H is taken off in halves.")
	a, b, keptA, keptB := RSI, RDX, X12, X11
	f.IMUL3Q(imm8(48), RCX, RAX)
	f.ADDQ(RAX, a)
	f.ADDQ(RAX, b)
	f.VMOVQ(a, keptA)
	f.VMOVQ(b, keptB)
	step384x.check(placeOf(places(stepRounds), "z"), stepRoom)
	loop384x(f, step384x, func() {
		f.note("the column, sixteen bytes at a time since the address steps (x86.go)")
		f.VMOVQ(keptA, a)
		f.VMOVQ(keptB, b)
		f.SUBQ(imm8(48), a)
		f.SUBQ(imm8(48), b)
		f.VMOVQ(a, keptA)
		f.VMOVQ(b, keptB)
		for i, from := range []Mem{at(0, a), at(0, b), at(6, b), at(-6, a)} { // x, n, m and v
			for k := 0; k < 6; k += 2 {
				f.VMOVDQU(from.Offset(8*k), X0)
				f.VMOVDQU(X0, at(6*i+k, RCX))
			}
		}
	})
}

// put384 makes p − z as the complement of z plus p + 1, unless z or the mask in BX is zero. It loads nothing (x86.go).
func put384(f *file) {
	f.note("under the mask, p − z as the complement of z plus p + 1")
	f.VPOR(X0, X1, X12)
	for j := 2; j < 6; j++ {
		f.VPOR(xmm(j), X12, X12)
	}
	mask := RBX
	f.VMOVQ(X12, RAX)
	f.NEGQ(RAX)
	f.note("all ones unless z is zero")
	f.SBBQ(RAX, RAX)
	f.ANDQ(RAX, mask)
	f.VMOVQ(mask, X13)
	f.MOVL(mask.As32(), EAX)
	f.MOVQ(mask, RDX)
	f.SHLQ(imm8(32), RDX)
	f.note("the 1 is the first carry, which vpxor, vmovq, mov and lea leave alone")
	f.BTL(imm8(0), mask.As32())
	for j, p := range []Op{RAX, RDX, RAX, mask, mask, mask} {
		f.VPXOR(X13, xmm(j), X12)
		f.VMOVQ(X12, R8)
		f.ADCQ(p, R8)
		f.MOVQ(R8, at(j, RDI))
		if j == 0 {
			f.LEAQ(ptr(mask).Idx(mask, 1), RAX)
		}
	}
}

func mulx384(f *file) {
	products384x(f)
	sums384x(f)
	leave128(f)
	loops384x(f)
	mov(f, "384", 6)
	scan(f, "384", 6, 6, func() { put384(f) })
	f.begin("GET384x", "GET: clears the top words, and runs on into SET384x.")
	for i := 6; i < 9; i++ {
		f.MOVQ(I32(0), at(i, RDI))
	}
	f.begin("SET384x", "SET: a copy of six words.")
	f.XORL(EBX, EBX)
	f.MOVL(I32(1), ECX)
	f.JMP(unitAt("mov384x"))
}
