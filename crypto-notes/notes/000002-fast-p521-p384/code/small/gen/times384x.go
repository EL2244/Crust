package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]P on P-384 in words, by 64 signed odd windows of six bits and the tangent doubling (chapters 2 and 4). A point is
// (x·F², n = 2y·F³) at a scale F. The chain runs on the curve on which the entries of the table are affine. Its state
// has the numerator L = 3X² + aZ⁴ of the tangent, and each step gives the opposite of its result.
//
// No step fails for 0 < k < n (p384SixAway_loop in the note's proofs, Scalar/WindowSchemes.lean). The scalar k' is odd,
// is ±k modulo n, and 0 < k' ≤ n + 254. Before digit d of place i comes, the chain holds 64A with A odd and positive. For
// i > 0, 0 < 64A ± d < n. For i = 0, 64A + d = k' ≠ n, and 64A − d = n would need k' = n − 102, which recode avoids. The
// order is odd, so doublings do not fail.
// In the table each denominator is 2y of some jP, or a difference of x of iP and jP with i ≠ j and i + j < 64.

// The doubling (catalogue, dbl-tangent-negsq-4m4s) in the order of the loop: g = −N² makes all its sums additions. The
// last of six has no tangent. The addition is madd-neg-tangent-half-10m3s, the ends ladder-start-frame and ladder-end-frame.
const tangent384, double384x = "W := D*D; g = -N*N; L = L*N + W", "D = X*g; X = L*L + 2*D; D ~ X + D; Z = Z*N; W := L*D; N = g*g + 2*W"
const add384x = `zz = Z*Z; h = x*zz - X; zzz = Z*zz; hh = h*h; r = n*zzz - N; R = half(r); S = X*hh; J = h*hh; X = R*R - 2*S - J
	w = X - S; v = w - J; Z = Z*h; N = r*w + N*J; L = w*v + R*N; g = -N*N`
const start384x = "f = F*F; a = X - f; b ~ X + f; t = a*b; L ~ 2*t + t; g = -N*N"
const end384x = "Z = Z*F; N = half(N)"

// conjugates384x gives c + q and c − q at the new scale from n of both at the old one (u, v), x of both and n of q at the new
// one, and l, which is the growth of the scale over twice the difference of x. If u is of −c, the slopes change sides
// and signs.
func conjugates384x(p *lines, c, q int, minus bool, l string) {
	for _, e := range []int{1, -1} {
		slope, run, last := "s = u - v", "xq - X", "- nq"
		if e < 0 != minus {
			slope = "s ~ u + v"
		}
		if minus {
			run = "X - xq"
		}
		if e < 0 {
			last = "+ nq"
		}
		text := slope + "; s = s*l; X = s*s - xc - xq; d = " + run + "; s ~ 2*s; N = s*d " + last
		p.run(text, "u", nameOf("u", c), "v", nameOf("u", q), "xc", nameOf("c", c), "xq", nameOf("x", q), "nq", nameOf("n", q),
			"X", nameOf("x", c+e*q), "N", nameOf("n", c+e*q), "l", l)
	}
}

func nameOf(s string, j int) string { return fmt.Sprint(s, j) }

// table384x makes P, 3P, … 63P at one scale F from (x, y, z), in 160 products and 57 squares
// (odd-63-jacobian). From −3P come 6P, −12P, 24P and −48P by doubling, the others in two levels of sums.
func table384x(p *lines) {
	// P at the scale z has the tangent l; (b, gg) is P and X the x of 2P at z·u.
	p.run("z2 = z*z; z4 = z2*z2; u ~ 2*y; l = x*x - z4; l ~ 2*l + l; g = u*u; b = g*x; gg = g*g; X = l*l - 2*b")
	// s is the slope from P to 2P at z·F, where P is (x1, n1) and −3P is (X0, N0) with the tangent L.
	p.run("h = X - b; m = b - X; s = l*m - gg; h2 = h*h; h3 = h*h2; F = u*h; x1 = b*h2; n1 = gg*h3")
	p.run("X0 = s*s - 2*x1 - h3; d = X0 - x1; e = d - h3; s2 ~ 2*s; N0 = s2*d + n1; L = d*e + s*N0")
	for i := range 4 { // a doubling takes the scale times N, at which the point before is (b, gg)
		text := "g = N$*N$; b$ = X$*g; X@ = L*L - 2*b$; D = X@ - b$; " + []string{"N@ = g*g + 2*L*D", "gg$ = g*g; L2 ~ 2*L; N@ = L2*D + gg$"}[i%2]
		if i < 3 {
			text += "; L = L*N@ + D*D"
		}
		p.run(withNumbers(text, i, i+1))
	}
	// At the scale of 12P, which is q times F: P and 3P as (e, u), and the differences of x for 6 ± 1, 12 ± 1 and 12 ± 3.
	p.run("q = N0*N1; q2 = q*q; q3 = q*q2; e1 = x1*q2; u1 = n1*q3; e3 = X0*q2; u3 = -N0*q3; H1 = b1 - e1; H2 = X2 - e1; H3 = X2 - e3")
	// The next scale is f = 2·H1·H2·H3·m times that, and r = f/m times that of 48P.
	p.run("m = N2*N3; a = H1*H3; v = H2*m; f = a*v; f ~ 2*f; r = H2*a; r ~ 2*r; f2 = f*f; f3 = f*f2; r2 = r*r; r3 = r*r2")
	p.run("F = F*q; F = F*f; x1 = e1*f2; n1 = u1*f3; x3 = e3*f2; n3 = u3*f3; c6 = b1*f2; c12 = X2*f2; l1 = H3*v; l2 = m*a; l3 = H1*v")
	p.same("u6", "gg1", "u12", "N2")
	conjugates384x(p, 6, 1, false, "l1")
	conjugates384x(p, 12, 1, true, "l2")
	conjugates384x(p, 12, 3, true, "l3")
	for j := 1; j < 64; j += 2 { // from here on x and n are entries of the table, e and u the same at the scale before
		if j < 16 {
			p.same(nameOf("e", j), nameOf("x", j), nameOf("u", j), nameOf("n", j))
		}
		p.pin(withNumbers("x$ n$", j, 0), tableAt384x+48*(j-1), 48)
	}
	p.run("e24 = b3*r2; u24 = gg3*r3; e48 = X4*r2; u48 = N4*r3")
	var pairs [][2]int
	for _, c := range []int{24, 48} {
		for q := 1; q < c/3; q += 2 {
			pairs = append(pairs, [2]int{c, q})
		}
	}
	last := len(pairs) - 1
	for i, pair := range pairs { // a and b are the products of the differences up to i and from i on
		p.run(nameOf("d", i) + withNumbers(" = e$ - e@", pair[0], pair[1]))
		if i > 0 {
			p.run(withNumbers("a$ = a@*d$", i, i-1))
		}
		p.same("a0", "d0")
	}
	p.same(nameOf("b", last), nameOf("d", last))
	p.run(withNumbers("f ~ 2*a$; f2 = f*f; f3 = f*f2; F = F*f; F = F*z; c24 = e24*f2; c48 = e48*f2", last, 0))
	for q := 1; q < 16; q += 2 {
		p.run(withNumbers("x$ = e$*f2; n$ = u$*f3", q, 0))
	}
	for i := last; i >= 0; i-- {
		l := map[int]string{0: "b1", last: nameOf("a", last-1)}[i]
		if l == "" {
			l = "l"
			p.run(withNumbers("l = a$*b@;", i-1, i+1) + withNumbers("b$ = b@*d$", i, i+1))
		}
		conjugates384x(p, pairs[i][0], pairs[i][1], pairs[i][0] == 48, l)
	}
}

// The frame, in bytes. The rows take the place of the values from which the table was made.
const (
	stateAt384  = roomOf384            // g X D L N Z, and what an addition needs
	savedAt384  = stateAt384 + 14*48   // registers and the address of the result
	minusAt     = savedAt384 + 64      // a mask: k is −k'
	signsAt384  = minusAt + 16         // (k' − 1)/2 + 2^383, and two words of zero
	masksAt384  = signsAt384 + 64      // a word for each look-up
	scaleAt     = masksAt384 + 128     // F
	tableAt384x = scaleAt + 48         // 32 entries
	rowsAt384x  = tableAt384x + 32*96  // 64 entries
	planesAt    = rowsAt384x + 64*96   // the table by bytes
	frameOf384  = planesAt + 32*96 + 8 // SP is a multiple of 16
)

// state384 has L and D unbound, and all else up to p, between all pieces.
func state384(given string) *lines {
	p := newLines()
	p.pin("g X D L N Z", stateAt384, 48)
	p.pin("F", scaleAt, 0)
	p.given(given, upToP)
	p.given("L D", unbound)
	return p
}

// bytes16 is a constant of sixteen bytes.
func bytes16(at func(i int) int) Mem {
	var b [16]byte
	for i := range b {
		b[i] = byte(at(i))
	}
	return word(binary.LittleEndian.Uint64(b[:]), binary.LittleEndian.Uint64(b[8:]))
}
func every(x int) Mem { return bytes16(func(int) int { return x }) }

// routineNamed is the row of a routine for x86-64.
func routineNamed(symbol string) routine {
	rows := slices.Concat(routines("X86", 384), routines("X86", 521), routines("OPEN", 384))
	i := slices.IndexFunc(rows, func(r routine) bool { return r.symbol == symbol })
	require(i >= 0, "c/routines.h lacks "+symbol)
	return rows[i]
}

// takesStack stops the generator unless the row has so many bytes, with all return addresses. The unit that calls a
// routine probes the stack by the row, and END clears it by the row: the routines themselves clear nothing.
func takesStack(symbol string, bytes int) {
	require(routineNamed(symbol).stack >= bytes, fmt.Sprint("c/routines.h has too little stack for ", symbol, ": ", bytes))
}

// opens and closes are the ends of a routine with a frame of size bytes, whose leaves call nothing.
func opens(f *file, size, saved int) {
	takesStack(f.unit, size+16)
	f.other("ENDBR64")
	f.SUBQ(imm32(size), RSP)
	f.line("\t.cfi_def_cfa_offset %d", size+8)
	for i, r := range append(kept[:6:6], RDI) {
		f.MOVQ(r, byteAt(saved+8*i, RSP))
		if r != RDI {
			f.line("\t.cfi_rel_offset %s, %d", register(r), saved+8*i)
		}
	}
}
func closes(f *file, size, saved int) {
	for i, r := range kept {
		fetch(f, byteAt(saved+8*i, RSP), r)
		f.line("\t.cfi_restore %s", register(r))
	}
	f.ADDQ(imm32(size), RSP)
	f.line("\t.cfi_def_cfa_offset 8")
	f.RET()
}

// recode takes the odd one of k and n − k from SI, and leaves all ones in DI if that is n − k. With away, an even one
// below 256 is taken plus n instead, which turns the sign. It stores (k' − 1)/2 + 2^383, whose bits are signs: k' is
// the sum of ±2^i.
func recode(f *file, signs int, away bool) {
	odd, even, n := acc, []GPPhysical{R14, R15, RBX, RBP, RAX, RCX}, elliptic.P384().Params().N
	nth := func(i int) U64 { return U64(new(big.Int).Rsh(n, uint(64*i)).Uint64()) }
	copyWords(f, odd, six(RSI))
	for i, r := range even {
		f.MOVQ(nth(i), r)
	}
	carries(f.SUBQ, f.SBBQ, even, odd)
	f.MOVL(odd[0].As32(), EDI)
	f.ANDL(imm8(1), EDI)
	f.SUBQ(imm8(1), RDI)
	for i := range odd {
		f.MOVQ(odd[i], RDX)
		f.CMOVQCS(even[i], odd[i])
		f.CMOVQCS(RDX, even[i])
	}
	if away {
		require(nth(0) < 1<<64-256, "n plus a byte carries")
		f.MOVQ(nth(0), RDX)
		f.ADDQ(even[0], RDX)
		f.SHRQ(imm8(8), even[0])
		for _, r := range even[1:] {
			f.ORQ(r, even[0])
		}
		f.CMPQ(even[0], imm8(1))
		for i, r := range odd {
			f.CMOVQCS(RDX, r)
			if i < 5 {
				f.MOVQ(nth(i+1), RDX)
			}
		}
		f.SBBQ(RDX, RDX)
		f.XORQ(RDX, RDI)
	}
	f.MOVL(I32(1), EDX)
	for i, r := range odd {
		f.SHRQ(imm8(1), append(odd[1:6:6], RDX)[i], r)
		f.MOVQ(r, byteAt(signs+8*i, RSP))
	}
	f.note("a signal would save these words at every later step")
	clear32(f, append(odd[:6:6], even...)...)
	f.VPXOR(X0, X0, X0)
	f.VMOVDQU(X0, byteAt(signs+48, RSP))
}

// unpacked interleaves a and b, the low halves to a and the high ones to c.
func unpacked(low, high func(a, b, c Op), a, b, c Op) {
	high(b, a, c)
	low(b, a, a)
}

// masks384 widens byte j of s, which is 0 or 255, to word j. It changes X2.
func masks384(f *file, s Op, at, columns int) {
	for j := 0; j < columns; j += 2 {
		f.VPSHUFB(bytes16(func(i int) int { return j + i/8 }), s, X2)
		f.VMOVDQU(X2, byteAt(at+8*j, RSP))
	}
}

// look writes a leaf that takes an entry of twelve words for each column from a table of 16·groups entries. The table
// is stored by bytes: for each word, group and byte of the word, that byte of the 16 entries. A shuffle takes a byte for
// all columns; its control (index ^ 16g) + 0x70 has the top bit clear for group g alone, and else gives zero. All of the
// table is read, and the time of shuffles does not depend on their controls (chapter 13).
// DI: table, SI: rows, DX: masks that complement the last six words, X0: an index for each column.
func (g *writer384) look(groups, columns, stride int) {
	g.call(fmt.Sprint("look", groups, "x", columns, "x", stride), func() {
		control := func(i int) Op { // five in registers
			if i < 5 {
				return xmm(11 + i)
			}
			return byteAt(8+16*(i-5), RSP)
		}
		for i := range groups {
			g.VPXOR(every(16*i), X0, X1)
			g.VPADDB(every(0x70), X1, X1)
			g.VMOVDQU(X1, control(i))
		}
		g.LEAQ(word(make([]uint64, 16)...), RAX)
		g.MOVL(I32(2), R8L)
		g.label("half")
		g.MOVL(I32(6), ECX)
		g.label("word")
		for b := range 8 {
			for i := range groups {
				to := []Op{xmm(b), X8}[oneIf(i > 0)]
				g.VMOVDQU(byteAt(128*i+16*b, RDI), to)
				g.VPSHUFB(control(i), to, to)
				if i > 0 {
					g.VPOR(X8, xmm(b), xmm(b))
				}
			}
		}
		g.note("from bytes to words")
		vex := func(f func(...Op)) func(a, b, c Op) { return func(a, b, c Op) { f(a, b, c) } }
		r := []Op{X0, X1, X2, X3, X4, X5, X6, X7}
		for step, pair := range [][2]func(...Op){{g.VPUNPCKLBW, g.VPUNPCKHBW}, {g.VPUNPCKLWD, g.VPUNPCKHWD}, {g.VPUNPCKLDQ, g.VPUNPCKHDQ}} {
			next, spare := make([]Op, 8), Op(xmm(8+step))
			for i := range 4 { // the registers are numbered by the columns so far, then by the bytes still apart
				unpacked(vex(pair[0]), vex(pair[1]), r[2*i], r[2*i+1], spare)
				within := 4 >> step
				at := i/within*2*within + i%within
				next[at], next[at+within], spare = r[2*i], spare, r[2*i+1]
			}
			r = next
		}
		for j := 0; j < columns; j += 2 {
			g.VPXOR(at(j, RAX), r[j/2], r[j/2])
			g.VMOVQ(r[j/2], byteAt((columns-1-j)*stride, RSI))
			g.VMOVHPS(r[j/2], byteAt((columns-2-j)*stride, RSI))
		}
		g.ADDQ(imm32(128*groups), RDI)
		g.ADDQ(imm8(8), RSI)
		g.DECL(ECX)
		g.JNE(g.to("word"))
		g.MOVQ(RDX, RAX)
		g.DECL(R8L)
		g.JNE(g.to("half"))
		g.RET()
	})
}

// copyBytes copies bytes, sixteen at a time.
func copyBytes(f *file, from, to Mem, n int) {
	for i := 0; i < n; i += 16 {
		f.VMOVDQU(from.Offset(i), X0)
		f.VMOVDQU(X0, to.Offset(i))
	}
}

// ahead384 asks for the text and the data of a routine.
func ahead384(f *file, symbol string, parts ...string) {
	f.begin(symbol+"_ahead", "Asks for the lines of the routine.")
	for _, part := range parts {
		f.LEAQ(codeAt(unitAt(part)), RAX)
		f.line("\tmovl $((L%s_to - L%[1]s + 127) >> 7), %%r9d", part)
		f.CALL(unitAt("ask"))
	}
	f.RET()
}

func tableLines384() *lines {
	p := newLines()
	p.pin("x y z", rowsAt384x, 48)
	p.pin("F", scaleAt, 0)
	p.given("x y z", upToP)
	table384x(p)
	p.split()
	require(p.place(rowsAt384x+3*48, 48) <= planesAt, "the room for the table")
	return p
}

func times384x(g *writer384) {
	const symbol = "fastp384_times_adx"
	f := g.file
	frame := func(at int) Mem { return byteAt(at, RSP) }
	run := func(given, text string, how int, rows bool) {
		p := state384(given)
		if rows {
			p.row("x", 0, upToP)
			p.row("n", 48, upToP)
		}
		p.run(text)
		p.split()
		require(p.place(stateAt384+6*48, 48) <= savedAt384, "the room for an addition")
		g.write(p, ranges384(p, "L", "D"), how)
	}
	f.begin(symbol, "DI = [k]P as (X, Y, Z), for 0 < k < n at SI and P = (X, Y, Z) at DX, on the curve, below p and with Z ≠ 0.")
	opens(f, frameOf384, savedAt384)
	copyBytes(f, ptr(RDX), frame(rowsAt384x), 3*48)
	recode(f, signsAt384, true)
	f.VMOVQ(RDI, X0)
	f.VPUNPCKLQDQ(X0, X0, X0)
	f.VMOVDQU(X0, frame(minusAt))

	f.label("table")
	table := tableLines384()
	g.write(table, ranges384(table), byCalls)

	f.label("planes")
	f.note("three rounds of interleaving turn 16 entries by 8 bytes")
	f.LEAQ(frame(tableAt384x), RSI)
	f.LEAQ(frame(planesAt), RDI)
	f.MOVL(I32(2), R8L)
	f.label("group")
	f.MOVL(I32(12), ECX)
	f.label("word")
	r := []Op{X0, X1, X2, X3, X4, X5, X6, X7}
	for i, x := range r {
		f.VMOVQ(byteAt(96*i, RSI), x)
		f.VMOVQ(byteAt(96*(i+8), RSI), X8)
		f.VPUNPCKLBW(X8, x, x)
	}
	for step := range 3 {
		next, spare := []Op{}, Op(xmm(8+step))
		for i := range 4 {
			f.VPUNPCKHBW(r[i+4], r[i], spare)
			f.VPUNPCKLBW(r[i+4], r[i], r[i])
			next, spare = append(next, r[i], spare), r[i+4]
		}
		r = next
	}
	for b, x := range r {
		f.VMOVDQU(x, byteAt(16*b, RDI))
	}
	f.ADDQ(imm8(8), RSI)
	f.ADDQ(I32(256), RDI)
	f.DECL(ECX)
	f.JNE(f.to("word"))
	f.ADDQ(I32(15*96), RSI)
	f.SUBQ(I32(32*96-128), RDI)
	f.DECL(R8L)
	f.JNE(f.to("group"))

	f.note("16 digits a turn. Digit i is 2w − 63 for its six bits w, and goes to row 63 − i. A window turns the sign seven times,")
	f.note("so entries are negated for even i, and for i = 63, which is not added")
	f.LEAQ(frame(signsAt384), RBX)
	f.LEAQ(frame(rowsAt384x+48*96), RBP)
	var turns []uint64
	for i := range 8 {
		turns = append(turns, 0x00ff00ff00ff00ff|uint64(oneIf(i == 7))*0xff<<56)
	}
	f.LEAQ(word(turns...), R12)
	f.MOVL(I32(4), R13L)
	f.label("digits")
	f.VMOVDQU(ptr(RBX), X0)
	f.VPSHUFB(bytes16(func(i int) int { return i/4*3 + i%4 | oneIf(i%4 == 3)<<7 }), X0, X1)
	f.VPXOR(X0, X0, X0)
	for i := range 4 {
		f.VPSLLD(imm8(2*i), X1, X2)
		f.VPAND(bytes16(func(j int) int { return 63 * oneIf(j%4 == i) }), X2, X2)
		f.VPOR(X2, X0, X0)
	}
	f.VPCMPGTB(every(31), X0, X1)
	f.VPXOR(every(255), X1, X1)
	f.remark("all ones for a negative digit")
	f.VPXOR(X1, X0, X0)
	f.VPAND(every(31), X0, X0)
	f.VPXOR(frame(minusAt), X1, X1)
	f.VPXOR(ptr(R12), X1, X1)
	masks384(f, X1, masksAt384, 16)
	f.LEAQ(frame(planesAt), RDI)
	f.MOVQ(RBP, RSI)
	f.LEAQ(frame(masksAt384), RDX)
	g.look(2, 16, 96)
	f.note("p − n is the complement of n plus p + 1")
	f.LEAQ(frame(masksAt384), RSI)
	f.LEAQ(byteAt(15*96+48, RBP), R8)
	f.MOVL(I32(16), R9L)
	f.label("negate")
	step(f, ptr(RSI), RDX)
	underP(f)
	f.SUBQ(RDX, RAX)
	carries(f.ADDQ, f.ADCQ, six(R8), pUnderMask)
	f.ADDQ(imm8(8), RSI)
	f.SUBQ(imm8(96), R8)
	f.DECL(R9L)
	f.JNE(f.to("negate"))
	f.ADDQ(imm8(12), RBX)
	f.SUBQ(I32(16*96), RBP)
	f.ADDQ(imm8(16), R12)
	f.DECL(R13L)
	f.JNE(f.to("digits"))

	f.label("start")
	at := state384("").fixed
	copyBytes(f, frame(rowsAt384x), frame(at["X"]), 48)
	copyBytes(f, frame(rowsAt384x+48), frame(at["N"]), 48)
	f.LEAQ(word(1, 0, 0, 0, 0, 0), RAX)
	copyBytes(f, ptr(RAX), frame(at["Z"]), 48)
	run("X N F", start384x, byCalls, false)
	f.note("the row in X13, the windows and doublings to come in X14 and X15")
	f.LEAQ(frame(rowsAt384x+96), RAX)
	f.VMOVQ(RAX, X13)
	f.MOVL(I32(63), EAX)
	f.label("window")
	f.VMOVQ(RAX, X14)
	f.MOVL(I32(6), EAX)
	f.VMOVQ(RAX, X15)
	f.LEAQ(frame(intoFrame), RSI)
	f.JMP(f.to("double"))
	f.line("\t.p2align 6, 0xcc")
	f.label("tangent")
	f.timed("times384x_tangent", nil, func() { run("N", tangent384, inPlace384, false) })
	f.label("double")
	f.timed("times384x_double", nil, func() { run("X N Z g", double384x, inPlace384, false) })
	f.VMOVQ(X15, RAX)
	f.DECL(EAX)
	f.VMOVQ(RAX, X15)
	f.JNE(f.to("tangent"))
	f.label("add")
	run("X N Z", add384x, mixed, true)
	f.VMOVQ(X13, RAX)
	f.ADDQ(imm8(96), RAX)
	f.VMOVQ(RAX, X13)
	f.VMOVQ(X14, RAX)
	f.DECL(EAX)
	f.JNE(f.to("window"))

	f.label("end")
	run("N Z F", end384x, byCalls, false)
	fetch(f, frame(savedAt384+48), RDI)
	for i, name := range strings.Fields("X N Z") {
		copyBytes(f, frame(at[name]), byteAt(48*i, RDI), 48)
	}
	closes(f, frameOf384, savedAt384)
	g.finish()
	f.line("L%s_to:", symbol)
	ahead384(f, symbol, symbol, "full384")
}
