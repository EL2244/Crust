package main

import (
	"crypto/elliptic"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// [k]P on P-521 by 87 signed odd windows of six bits, with one table of P, 3P, …, 63P (chapter 4). K is the odd one of k
// and n − k. With v_i the bits 6i + 1 to 6i + 6 of K + 2^522, the digits d_i = 2v_i − 63 give K = Σ d_i·64^i, and d_86 > 0.
//
// No step fails for 0 < k < n (p521Six_loop in the note's proofs, Scalar/WindowSchemes.lean). Before d_i is added, the
// sum is 64m·P with m odd, and the addition fails only if 64m or 64m ± d_i is a multiple of n. For i > 0 these lie between
// 0 and n. For i = 0, 64m + d_0 is K; 64m is even and below 2n; and 64m − d_0 = n needs d_0 < 0, since K < n, and
// |d_0| = n − 64m = 73 modulo 128, which is no digit. No point has order two. The scale of the table is a product of
// y(jP) and of x(iP) − x(jP) with i ≠ j and i + j < 64, none of which is zero.

// For the numerator L = 3X² + aZ⁴ of the tangent, the doublings keep nu = −L/2, h = Y², T = 6Xh, Y and Z, and begin with
// m = nu² and U = 2(m − 3Xh) (chapter 2, dbl2-slope-frame, but with a product for Z in each doubling). The new X is
// 4(m + U)/3, which is not made. A doubling changes the sign.
const double521x = `
	m = nu*nu; Z = 2*Z*Y; U = 2*m - T; a = U*U; p = U + nu + 2*h; q = 2*h - U - nu; W = 8*m + 8*U
	Y = 2*p*q + 2*m + 2*a; h = Y*Y; t = Y + nu; T := h*W; nu = t*t - 2*a - m - h`

// The sixth doubling gives (X, 4v, Z) at three times the scale, so that X needs no division. The addition of (x, y)
// (madd-tangent-common) has H, R, J = H³, V = XH² and D = R² − J − 3V, and gives (D + V, −RD − YJ, HZ) with
// L = D(D − J) − 2RY. It is taken at twice the scale, so that nu needs no halving: E = −8D and G = J − D.
const add521x = `
	m = nu*nu; c = 3*Y; Z = 2*Z*c; U = 2*m - T; S = nu*U; r = 2*h*h - S; v = 27*r; w = 32*v; X = 12*m + 12*U
	ZZ = Z*Z; yZ = y*Z; H = x*ZZ - X; R = yZ*ZZ - 4*v; HH = H*H; RR = R*R; J = H*HH; V = X*HH; Z = 2*H*Z
	E = 8*J + 24*V - 8*RR; G = 2*J + 3*V - RR; X = 4*RR - 4*J - 8*V
	Q := w*J; Y = R*E - Q; h = Y*Y; S := E*G; s = R + Y; nu = s*s - RR - h - S;` + slope521x
const slope521x = "g = 6*X; T := g*h"

// The first entry is taken at twice the scale too. F is the scale of the table.
const start521x = "F2 = F*F; F4 = F2*F2; xx = x*x; nu = 24*F4 - 24*xx; X = 4*x; Y = 8*y; Z = 2*z; h = Y*Y;" + slope521x

// pairs521x are the centres and offsets of the last level of the table.
var pairs521x = func() (list [][2]int) {
	for _, c := range centres521x {
		for _, o := range []int{1, 3, 5, 7}[:2+2*oneIf(c%24 == 0)] {
			list = append(list, [2]int{c, o})
		}
	}
	return list
}()
var centres521x = []int{24, 48, 12, 36, 60}

// The frame, in bytes: K, the mask for n − k, the address of the result, the number of the digit, the caller's SP, a
// count, the entries (c + o and c − o for each pair, then P, 3P, 5P, 7P), the centres (new x, old y), the offsets' old y,
// the planes, the state, three of its factors and the slots. Chosen entries and their signs take the places of the
// entries and the centres.
const (
	flipAt521x    = 96
	outAt521x     = 128
	placeAt521x   = 136
	stackAt521x   = 144
	countAt521x   = 152
	entriesAt521x = 160
	firstAt521x   = entriesAt521x + (32-4)*2*elementBytes
	centresAt521x = firstAt521x + 4*2*elementBytes
	offsetsAt521x = centresAt521x + 5*2*elementBytes
	stateAt521x   = offsetsAt521x + 4*elementBytes + 32*6*4*6
	signsAt521x   = centresAt521x // when these are done
	planesAt521x  = stateAt521x - 32*6*4*6
	factorsAt521x = stateAt521x + 10*elementBytes
	slotsAt521x   = factorsAt521x + 3*factorBytes
)

func state521x(given, text string) *lines {
	p := newLines()
	p.pin("nu T h Y z X x y", stateAt521x, elementBytes)
	p.pin("Z", nothing, 0) // of which the factors are enough
	p.pin("F", stateAt521x+9*elementBytes, 0)
	p.given(given, 0)
	if T := p.now[uncarried]; T != nil {
		T.wide = true
	}
	p.pin("*nu *Y *Z", factorsAt521x, factorBytes)
	p.run(text)
	return p
}

// conjugates521x gives c ± o at a new scale. There xc and xo are their x, and yo is the y of o. At the old scale, vc and
// vo are their y, and l is the growth of the scale over the difference of their x; or they are 2y, and l is half of it.
const conjugates521x = `
	e = vc - vo; f = vc + vo; s = e*l; t = f*l; u = xc + xo
	xp = s*s - u; xm = t*t - u; d = xo - xp; g = xo - xm; yp = s*d - yo; ym = t*g + yo`

// table521x makes all that the last level needs (after table-32-five-centres-217), from (x, y, z).
func table521x() *lines {
	p := state521x("x y z", "")
	delete(p.fixed, uncarried)
	for i, c := range centres521x {
		p.pin(withNumbers("X$ V$", c, 0), centresAt521x+2*elementBytes*i, elementBytes)
	}
	p.pin("X1 Y1 X3 Y3 X5 Y5 X7 Y7", firstAt521x, elementBytes)
	p.pin("V1 V3 V5 V7", offsetsAt521x, elementBytes)
	// P and −3P with its tangent as (x, n = 2y), at the scale s (three-common-9m6s)
	p.run(`u = 2*y; zz = z*z; xx = x*x; z4 = zz*zz; l = 3*xx - 3*z4; g = u*u; V = x*g; H = g*g; b = l*l - 3*V
		r = 2*l*b + 2*H; bb = b*b; J = b*bb; s = 2*u*b; t = 4*V; x1 = t*bb; t = 8*H; n1 = t*J
		x3 = r*r - 4*J - 2*x1; d = x1 - x3; n3 = 2*r*d + n1; e = d + 4*J; T := r*n3; L = d*e - T`)
	// Minus the double, at the scale times n (ladder-double-4m4s), where the point itself is (v, w). This gives 6P, −12P,
	// 24P and −48P.
	for j := 3; j < 48; j *= 2 {
		p.run(withNumbers("g$ = n$*n$; v$ = x$*g$; w$ = g$*g$; x@ = L*L - 2*v$; S = x@ - v$; n@ = 2*L*S + w$", j, 2*j))
		if j < 24 {
			p.run(withNumbers("T = S*S; L = L*n@ + T", j, 2*j))
		}
	}
	// 6P ± P is taken at the scale of 6P, which grows by a, and 48P ± 12P at that of 48P, which grows by b. Points are
	// now (u, V = y).
	p.run(`t = g3*n3; x1 = x1*g3; n1 = n1*t; t = g24*n24; x12 = v12*g24; t = w12*t; r = n6*n12; n12 = -t; n48 = -n48; r = r*n24
		d6 = x6 - x1; d48 = x48 - x12; l6 = r*d48; A = d6*l6; B = d6*d48; a = 2*A; b = 2*B; s = s*n3
		aa = a*a; bb = b*b; A = A*aa; B = B*bb; s = s*a; F = s*z; t = -w3
		u6 = x6*aa; u1 = x1*aa; V1 = n1*A; u3 = v3*aa; V3 = t*A
		u12 = x12*bb; V12 = n12*B; u24 = v24*bb; V24 = w24*B; u48 = x48*bb; V48 = n48*B`)
	p.run(conjugates521x, strings.Fields("vc n6 vo n1 l l6 xc u6 xo u1 yo V1 xp u7 xm u5 yp V7 ym V5")...)
	p.run(conjugates521x, strings.Fields("vc n48 vo n12 l d6 xc u48 xo u12 yo V12 xp u60 xm u36 yp V60 ym V36")...)
	// The scale grows by g, the product of the differences dj. Each lj = g/dj comes of those before (a) and behind (b).
	n := len(pairs521x)
	for j, q := range pairs521x {
		p.pin(nameOf("l", j), entriesAt521x+elementBytes*(4*j+3), 0)
		p.run(nameOf("d", j) + withNumbers(" = u$ - u@", q[0], q[1]))
	}
	p.run(withNumbers("a1 = d0; b$ = d@", n-2, n-1))
	for j := 1; j < n-1; j++ {
		p.run(withNumbers("a$ = a@*d@;", j+1, j) + withNumbers("b$ = b@*d@", n-2-j, n-1-j))
	}
	p.run(withNumbers("g = b0*d0; l0 = b0; l$ = a$; gg = g*g; F = F*g; G = g*gg", n-1, 0))
	for j := 1; j < n-1; j++ {
		p.run(withNumbers("l$ = a$*b$", j, 0))
	}
	for _, c := range centres521x {
		p.run(withNumbers("X$ = u$*gg", c, 0))
	}
	for o := 1; o < 8; o += 2 {
		p.run(withNumbers("X$ = u$*gg; Y$ = V$*G", o, 0))
	}
	return p
}

// level521x is a turn of the last level. l comes in the place of ym, as in the row.
func level521x() *lines {
	p := newLines()
	p.pin("xc vc xo yo vo xp yp xm ym", stateAt521x, elementBytes)
	p.pin("l", stateAt521x+8*elementBytes, 0)
	p.given("xc vc xo yo vo l", 0)
	p.run(conjugates521x)
	return p
}

// multiples521x lists the multiples of P in the order of the entries.
func multiples521x() (list []int) {
	for _, q := range pairs521x {
		list = append(list, q[0]+q[1], q[0]-q[1])
	}
	list = append(list, 1, 3, 5, 7)
	for j := 1; j < 64; j += 2 {
		require(slices.Contains(list, j) && len(list) == 32, "the table lacks an entry")
	}
	return list
}

// turn521x transposes eight rows of eight halves of words in Y0 to Y7, and lists the registers of the columns.
func turn521x(f *file) (r []Op) {
	for i := range 8 {
		r = append(r, y(i))
	}
	spare := Op(Y14)
	halves := func(which int) func(...Op) { return func(x ...Op) { f.VPERM2I128(U8(which), x[0], x[1], x[2]) } }
	for step, pick := range [][2]func(...Op){{f.VPUNPCKLDQ, f.VPUNPCKHDQ}, {f.VPUNPCKLQDQ, f.VPUNPCKHQDQ}, {halves(0x20), halves(0x31)}} {
		for i := range 8 {
			if j := i + 1<<step; i>>step&1 == 0 {
				pick[1](r[j], r[i], spare)
				pick[0](r[j], r[i], r[i])
				r[j], spare = spare, r[j]
			}
		}
	}
	return []Op{r[0], r[2], r[1], r[3], r[4], r[6], r[5], r[7]}
}

// A plane has the same half of a word of eight entries. A third has six planes for each group of entries.
func plane521x(base Register, group, half int) Mem { return byteAt(32*(6*group+half), base) }

// look521x writes the leaves that choose under masks and by vpermd, whose time does not depend on them (chapter 13).
func look521x(f *file) {
	minus, wanted := Y11, Y13
	state := state521x("x y", "").now
	f.begin("times521planes", "Writes the table as planes, in the order of the multiples.")
	f.LEAQ(called(entriesAt521x), RSI)
	f.LEAQ(called(planesAt521x), RDI)
	f.MOVL(I32(6), ECX)
	f.label("third")
	for group := range 4 {
		for i := range 8 {
			f.VMOVDQU(byteAt(2*elementBytes*slices.Index(multiples521x(), 16*group+2*i+1), RSI), y(i))
		}
		for half, r := range turn521x(f)[:6] {
			f.VMOVDQU(r, plane521x(RDI, group, half))
		}
	}
	f.ADDQ(imm8(32), RSI)
	f.ADDQ(imm32(32*6*4), RDI)
	f.DECL(ECX)
	f.JNE(f.to("third"))
	f.RET()

	f.begin("times521eight", "The entries and signs for the eight digits from 8·AX on. All planes are read.")
	f.LEAQ(ptr(RAX).Idx(RAX, 2), RAX)
	f.VMOVDQU(called(0).Idx(RAX, 2), X0)
	f.VPBROADCASTQ(X0, Y0)
	f.VPSRLVQ(wideWords([]uint64{1, 13, 25, 37}), Y0, Y1)
	f.VPSRLVQ(wideWords([]uint64{7, 19, 31, 43}), Y0, Y0)
	f.VPSLLQ(imm8(32), Y0, Y0)
	f.VPBLENDD(U8(0xaa), Y0, Y1, wanted)
	f.note("bit 5 is clear for a negative digit, whose entry has the complement of the other bits for its number")
	f.VPSLLD(imm8(26), wanted, Y0)
	f.VPSRAD(imm8(31), Y0, Y0)
	f.VPCMPEQD(Y1, Y1, Y1)
	f.VPXOR(Y0, Y1, Y0)
	f.VMOVDQU(Y0, called(signsAt521x))
	f.VPXOR(Y0, wanted, wanted)
	f.note("masks for the groups, by bits 3 and 4; vpermd reads those below")
	f.VPSLLD(imm8(27), wanted, Y0)
	f.VPSRLD(imm8(30), Y0, Y0)
	f.VPXOR(X2, X2, X2)
	for group := range 4 {
		f.VPCMPEQD(Y2, Y0, y(8+group))
		f.VPADDD(Y1, Y0, Y0)
	}
	f.LEAQ(called(planesAt521x), RSI)
	f.LEAQ(called(entriesAt521x), RDI)
	f.MOVL(I32(6), ECX)
	f.label("third")
	for half := range 6 {
		for group := range 4 {
			r := []Op{y(half), Y6}[min(group, 1)]
			f.VPERMD(plane521x(RSI, group, half), wanted, r)
			f.VPAND(y(8+group), r, r)
			if group > 0 {
				f.VPOR(r, y(half), y(half))
			}
		}
	}
	for i, r := range turn521x(f) {
		f.VMOVDQU(r, byteAt(2*elementBytes*i, RDI))
	}
	f.ADDQ(imm32(32*6*4), RSI)
	f.ADDQ(imm8(32), RDI)
	f.DECL(ECX)
	f.JNE(f.to("third"))
	constantsOpen(f)
	f.RET()

	f.begin("times521entry", "The entry for digit R15, to x and y of the state.")
	f.MOVL(R15L, EAX)
	f.ANDL(imm8(7), EAX)
	f.VPBROADCASTD(called(signsAt521x).Idx(RAX, 4), minus)
	f.IMUL3Q(imm32(2*elementBytes), RAX, RAX)
	for i := range 6 {
		f.VMOVDQU(called(entriesAt521x+32*((i+3)%6)).Idx(RAX, 1), y(i))
	}
	for i := range 3 {
		f.VMOVDQU(y(3+i), third(state["x"], i).Offset(8))
	}
	f.CALL(unitAt("times521signed"))
	for i := range 3 {
		f.VMOVDQU(y(i), third(state["y"], i).Offset(8))
	}
	f.RET()
	f.begin("times521signed", "Turns the element in Y0 to Y2 into 4p minus it, if Y11 is all ones, and carries.")
	require(most521x <= 2*(mask58-1), "4p is too small")
	for i := range 3 {
		f.VPXOR(minus, y(i), y(i))
		f.VPSUBQ(minus, y(i), y(i))
		f.VPAND(wideWords(twoP(2, i)), minus, Y3)
		f.VPADDQ(Y3, y(i), y(i))
	}
	carryInPlace(f, word(upShifts...))
	f.RET()
}

// body521x writes what stands between the ends, and returns the size of the frame.
func body521x(b *file) (end int) {
	write := func(name string, p *lines, form int) {
		used, _ := write521x(b, name, p, slotsAt521x, form)
		end = max(end, used)
	}
	state := state521x("Y z X x y", "").now
	count := local(countAt521x) // leaves keep no general register
	b.MOVQ(RDI, local(outAt521x))
	b.label("digits")
	b.note("K + 2^522, and all ones if K is n − k")
	w, even := []GPPhysical{RAX, RCX, RBX, RBP, R8, R9, R10, R11, R12}, R13
	for i, r := range w {
		b.MOVQ(U64(new(big.Int).Rsh(elliptic.P521().Params().N, uint(64*i)).Uint64()), r)
	}
	k := append(six(RSI), at(6, RSI), at(7, RSI), at(8, RSI))
	carries(b.SUBQ, b.SBBQ, w, k)
	b.MOVL(I32(1), even.As32())
	b.ANDQ(k[0], even)
	b.DECQ(even)
	for i, r := range w {
		b.XORQ(k[i], r)
		b.ANDQ(even, r)
		b.XORQ(k[i], r)
		if i == 8 {
			b.ORQ(I32(1<<(522-512)), r)
		}
		b.MOVQ(r, at(i, RSP))
	}
	b.VMOVQ(even, X0)
	b.VPBROADCASTQ(X0, Y0)
	b.VMOVDQU(Y0, local(flipAt521x))
	clear32(b, append(w, even)...)
	b.MOVQ(RAX, at(9, RSP))
	b.MOVQ(RAX, at(10, RSP))
	for c, name := range []string{"x", "y", "z"} {
		for i := range 3 {
			b.VMOVQ(at(9*c+i, RDX), X0)
			b.VMOVHPS(at(9*c+i+3, RDX), X0, X0)
			b.VMOVQ(at(9*c+i+6, RDX), X1)
			b.VINSERTI128(imm8(1), X1, Y0, Y0)
			b.VMOVDQU(Y0, third(state[name], i))
		}
	}
	constantsOpen(b)
	b.label("table")
	write("times521table", table521x(), short521x)
	b.note("for each pair, the places of its centre and its offset")
	var places []uint64
	for _, q := range pairs521x {
		places = append(places, uint64(2*elementBytes*slices.Index(centres521x, q[0])), uint64(elementBytes*(q[1]/2)))
	}
	b.XORL(ECX, ECX)
	b.label("pair")
	b.MOVQ(RCX, count)
	b.LEAQ(word(places...), RAX)
	b.VMOVDQU(ptr(RAX).Idx(RCX, 2), X0)
	b.IMUL3Q(imm8(4*elementBytes/8), RCX, RCX)
	b.VMOVQ(X0, RAX)
	b.VPSRLDQ(imm8(8), X0, X0)
	b.VMOVQ(X0, RBX)
	for i := range 15 {
		from := []Mem{local(centresAt521x+32*i).Idx(RAX, 1), local(firstAt521x+32*i-192).Idx(RBX, 2), local(offsetsAt521x+32*i-384).Idx(RBX, 1)}[i/6]
		b.VMOVDQU(from, Y0)
		b.VMOVDQU(Y0, local(stateAt521x+32*i))
	}
	row := func(i int) Mem { return local(entriesAt521x+32*i).Idx(RCX, 1) }
	made := func(i int) Mem { return local(stateAt521x + 5*elementBytes + 32*i) }
	for i := 9; i < 12; i++ {
		b.VMOVDQU(row(i), Y0)
		b.VMOVDQU(Y0, made(i))
	}
	write("times521level", level521x(), called521x)
	fetch(b, count, RAX)
	b.IMUL3Q(imm8(4*elementBytes/8), RAX, RCX)
	for i := range 12 {
		b.VMOVDQU(made(i), Y0)
		b.VMOVDQU(Y0, row(i))
	}
	b.LEAQ(byteAt(8, RAX), RCX)
	b.CMPQ(RCX, imm8(8*len(pairs521x)))
	b.JNE(b.to("pair"))
	b.label("start")
	b.CALL(unitAt("times521planes"))
	b.MOVL(I32(86/8), EAX)
	b.CALL(unitAt("times521eight"))
	b.MOVL(I32(86), R15L)
	b.CALL(unitAt("times521entry"))
	b.MOVQ(R15, local(placeAt521x))
	b.note("z = 1")
	b.MOVL(I32(1), EAX)
	b.VMOVQ(RAX, X0)
	b.VMOVDQU(Y0, third(state["z"], 0))
	b.VPXOR(X0, X0, X0)
	b.VMOVDQU(Y0, third(state["z"], 1))
	b.VMOVDQU(Y0, third(state["z"], 2))
	write("times521start", state521x("x y F z", start521x), short521x)
	fetch(b, local(placeAt521x), R15)
	b.label("window")
	b.TESTL(U32(7), R15L)
	b.JNE(b.to("chosen"))
	b.MOVL(R15L, EAX)
	b.SHRL(imm8(3), EAX)
	b.DECL(EAX)
	b.CALL(unitAt("times521eight"))
	b.label("chosen")
	b.DECL(R15L)
	b.MOVQ(R15, local(placeAt521x))
	b.CALL(unitAt("times521entry"))
	b.MOVL(I32(5), ECX)
	b.label("double")
	b.MOVQ(RCX, count)
	write("times521double", state521x("nu T h Y Z", double521x), inline521x)
	fetch(b, count, RCX)
	b.DECL(ECX)
	b.JNE(b.to("double"))
	b.label("add")
	write("times521add", state521x("nu T h Y Z x y", add521x), inline521x)
	fetch(b, local(placeAt521x), R15)
	b.TESTL(R15L, R15L)
	b.JNE(b.to("window"))
	b.label("result")
	write("times521end", state521x("Z F", "z = Z*F"), short521x)
	fetch(b, local(outAt521x), RCX)
	for c, name := range []string{"X", "Y", "z"} {
		for i := range 3 {
			b.VMOVDQU(third(state[name], i), y(i))
		}
		if name == "Y" {
			b.VMOVDQU(local(flipAt521x), Y11)
			b.CALL(unitAt("times521signed"))
		}
		for i := range 3 {
			b.VMOVQ(xmm(i), at(9*c+i, RCX))
			b.VMOVHPS(xmm(i), at(9*c+i+3, RCX))
			b.VEXTRACTI128(imm8(1), y(i), xmm(i))
			b.VMOVQ(xmm(i), at(9*c+i+6, RCX))
		}
	}
	return end
}

func times521x(f *file) {
	f.line("#ifndef FASTP_NO_ASM521")
	look521x(f)
	f.begin("fastp521_times_adx", "[k]P to DI, for 0 < k < n in nine words at SI and P = (X, Y, Z) on the curve at DX, with Z not zero. Coordinates are nine",
		"limbs of 58 bits, a word each, of at most 2^58 + 2^7 in and out.")
	f.other("ENDBR64")
	trial := x86File()
	trial.unit = f.unit
	end := body521x(trial)
	f.SUBQ(imm8(8*len(kept)), RSP)
	f.line("\t.cfi_def_cfa_offset %d", 8*len(kept)+8)
	for i, r := range kept {
		f.MOVQ(r, at(i, RSP))
		f.line("\t.cfi_rel_offset %s, %d", register(r), 8*i)
	}
	f.MOVQ(RSP, R14)
	f.line("\t.cfi_def_cfa_register %%r14")
	f.SUBQ(imm32(end), RSP)
	f.ANDQ(I32(-32), RSP)
	f.MOVQ(R14, local(stackAt521x))
	f.note("the frame of the caller begins %d bytes behind the address at %d(SP)", 8*len(kept)+8, stackAt521x)
	f.line("\t.cfi_escape 0x0f, 6, 0x77, %#x, %#x, 0x06, 0x23, %d", stackAt521x&127|128, stackAt521x>>7, 8*len(kept)+8)
	f.note("clears the slots, since every fourth word of the columns is read but not written")
	f.VPXOR(X0, X0, X0)
	f.LEAQ(local(slotsAt521x), RAX)
	f.LEAQ(local(end), RCX)
	f.label("clear")
	f.VMOVDQU(Y0, ptr(RAX))
	f.ADDQ(imm8(32), RAX)
	f.CMPQ(RAX, RCX)
	f.JNE(f.to("clear"))
	body521x(f)
	fetch(f, local(stackAt521x), RSP)
	f.line("\t.cfi_def_cfa %%rsp, %d", 8*len(kept)+8)
	for i, r := range kept {
		fetch(f, at(i, RSP), r)
	}
	f.ADDQ(imm8(8*len(kept)), RSP)
	f.line("\t.cfi_def_cfa_offset 8")
	f.RET()
	takesStack("fastp521_times_adx", 8+8*len(kept)+end+24+16) // 24 to align, and calls are two deep
	writeLeaves521x(f)
	f.begin("fastp521_times_adx_ahead", "Asks for the text above.")
	f.LEAQ(codeAt(unitAt("times521planes")), RAX)
	f.line("\tmovl $((Lfastp521_times_adx_ahead - Ltimes521planes + 127) >> 7), %%r9d")
	f.JMP(unitAt("ask"))
	f.line("#endif")
}

func init() { wordRoutines = append(wordRoutines, times521x) }
