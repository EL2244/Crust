package main

import (
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The fields for cores that get neither ifma nor avx2. Products are made in general registers, so the clock stays up.
// They keep the rules of x86.go, which compiled code does not. P-384 has the elements of
// c/p384.c and the tables of table_x there, P-521 the tables of c/p521.c.

func init() {
	for p, write := range map[string]func(*file){"384": mulx384, "521": mulx521} {
		units := map[string]string{"MUL": "mul" + p + "x+1", "MULBY": "mul" + p + "x+0", "MOV": "mov" + p + "x+1", "FILL": "mov" + p + "x+0"}
		for _, code := range []string{"TWICE", "STEP", "SET", "GET", "SQR", "ADD", "SUB", "SCAN"} {
			units[code] = code + p + "x"
		}
		units["BASE"], units["TIMES"] = "plain"+p+"routine+0", "plain"+p+"routine+1"
		x86Fields = append(x86Fields, x86Field{"mulx" + p, false, false, units, write})
	}
}

// The elements from d on that TWICE and STEP may write (c/machine.h).
const twiceRoom, stepRoom = 16, 28

// MUL, MULBY and SQR have one loop.
const mulDoc = "MUL if BX is 1 and MULBY if it is 0."
const sqrDoc = "SQR, a copy of the loop of MUL. BX is left over and may be secret. It moves BP, through which nothing is read."

// elements writes the loop over the n elements. The registers named move on by an element.
func elements(f *file, limbs int, moving []Register, body func()) {
	f.label("element")
	body()
	for _, r := range moving {
		f.ADDQ(imm8(8*limbs), r)
	}
	f.DECQ(RCX)
	f.JNE(f.to("element"))
	f.RET()
}

func mov(f *file, p string, limbs int) {
	f.begin("mov"+p+"x", "MOV if BX is 1, FILL if it is 0. As copy in c/words.h.")
	f.IMUL3Q(imm8(8*limbs), RBX, RBX)
	elements(f, limbs, []Register{RDI}, func() {
		r, step := X0, 2
		if limbs == 12 { // as wide as the loads that will read it
			r, step = Y0, 4
		}
		for i := 0; i < limbs; i += step {
			f.VMOVDQU(at(i, RSI), r)
			f.VMOVDQU(r, at(i, RDI))
		}
		f.ADDQ(RBX, RSI)
	})
}

// scan takes put, which stores at DI the entry in the lowest lanes of Y0, Y1, .., negated under the mask in BX. It may
// change AX, BX, DX, R8, X11 and X12.
func scan(f *file, p string, limbs, words int, put func()) {
	narrow := limbs == 6 // P-384 has no instruction on 256 bits (chapter 11)
	f.begin("SCAN"+p+"x", "SCAN, with DX = &digits, R9 = &table, R10 = entries. As look_up in c/words.h, but four digits in one pass",
		"(chapter 5). A register holds a limb of a group of four entries; a permutation",
		"brings each lane its entry, and a mask keeps it if the group is the wanted one. A digit has the sign in bit 0, the place",
		"in bits 1 and 2, and the group above; DIGITS sets no tag here. The table has all x, then all n (put in c/words.h).",
		"CX digits give x to DI and n to SI. Then DI is the pointer in use, R12 the other, and R11 keeps that for x; SI runs",
		"along the table, R13 along the digits, and BP counts them. Lanes past the last digit are not stored.",
		map[int]string{6: "Here a register holds half a limb of the four entries, and a byte shuffle picks or gives zero."}[limbs])
	d, xs, other, digits, left, table, entries, from, signed, i := RDI, R11, R12, R13, RBP, R9, R10, RSI, RDX, RCX
	minusOne, digit, order, groups, here, picked := Y15, Y14, Y13, Y12, Y11, Y10
	f.MOVQ(d, xs)
	f.MOVQ(RSI, other)
	f.MOVQ(RDX, digits)
	f.MOVQ(RCX, left)
	upper := func(j int) Op { return xmm(limbs + j) }
	kept := X10
	if narrow {
		kept = X15
	} else {
		f.VPCMPEQQ(minusOne, minusOne, minusOne)
	}
	f.label("four")
	f.MOVQ(table, from)
	f.MOVQ(xs, d)
	f.note("0 for the x, then 1 for the n")
	f.XORL(signed.As32(), signed.As32())
	f.label("half")
	f.note("four digits, in a load of sixteen bytes since the address steps (gen/x86.go)")
	f.VMOVDQU(ptr(digits), digit.AsX())
	f.MOVQ(entries, RCX)
	if narrow {
		bytes, order, t := X14, X13, X12
		f.note("the four bytes of entry i are 4i to 4i + 3, counted from the first group, as in scan of gen/avx2.go")
		f.VPSRLW(imm8(1), bytes, bytes)
		f.VPSLLW(imm8(2), bytes, bytes)
		f.VPUNPCKLWD(bytes, bytes, bytes)
		f.VPSLLW(imm8(8), bytes, t)
		f.VPOR(t, bytes, bytes)
		f.VPOR(word(0x0302010003020100, 0x0302010003020100), bytes, bytes)
		for j := range limbs {
			f.VPXOR(xmm(j), xmm(j), xmm(j))
			f.VPXOR(upper(j), upper(j), upper(j))
		}
		f.label("group")
		f.note("sets the top bit, which gives zero, for bytes from 16 on")
		f.VPADDUSB(word(0x7070707070707070, 0x7070707070707070), bytes, order)
		f.VPSUBB(word(0x1010101010101010, 0x1010101010101010), bytes, bytes)
		for j := range 2 * limbs {
			f.VMOVDQU(byteAt(16*j, from), t)
			f.VPSHUFB(order, t, t)
			r := []Op{xmm(j / 2), upper(j / 2)}[j%2]
			f.VPOR(t, r, r)
		}
	} else {
		f.VPMOVZXWQ(digit.AsX(), digit)
		f.VPSLLQ(imm8(61), digit, order)
		f.note("k, the place in the group")
		f.VPSRLQ(imm8(62), order, order)
		f.VPADDQ(order, order, order)
		f.VPSHUFD(U8(lowUp), order, order)
		f.VPSLLQ(imm8(32), minusOne, Y12)
		f.note("(2k, 2k + 1), the halves of word k")
		f.VPSUBD(Y12, order, order)
		f.note("the groups still to pass")
		f.VPSRLQ(imm8(3), digit, groups)
		for j := range limbs {
			f.VPXOR(xmm(j), xmm(j), xmm(j))
		}
		f.label("group")
		f.VPXOR(here.AsX(), here.AsX(), here.AsX())
		f.VPCMPEQQ(here, groups, here)
		f.VPADDQ(minusOne, groups, groups)
		for j := range limbs {
			f.VPERMD(byteAt(32*j, from), order, picked)
			f.VPAND(here, picked, picked)
			f.VPOR(picked, y(j), y(j))
		}
	}
	f.ADDQ(imm32(32*limbs), from)
	f.SUBQ(imm8(4), RCX)
	f.JNE(f.to("group"))
	if narrow {
		f.note("limb j of two entries in Xj, and of the other two six registers on")
		for j := range limbs {
			f.VPUNPCKHDQ(upper(j), xmm(j), X12)
			f.VPUNPCKLDQ(upper(j), xmm(j), xmm(j))
			f.VMOVDQU(X12, upper(j))
		}
	}
	f.label("element") // number i of the four; CX is zero after the groups
	f.note("all ones for the n of a negative digit; DX waits in a vector register")
	f.MOVWLZX(ptr(digits).Idx(i, 2), EBX)
	f.ANDL(signed.As32(), EBX)
	f.NEGQ(RBX)
	f.VMOVQ(signed, kept)
	put()
	f.note("the next lane down")
	for j := range limbs {
		if narrow {
			f.VPALIGNR(imm8(8), xmm(j), upper(j), xmm(j))
			f.VPSRLDQ(imm8(8), upper(j), upper(j))
		} else {
			f.VPERMQ(U8(0x39), y(j), y(j))
		}
	}
	f.ADDQ(imm8(8*words), d)
	f.VMOVQ(kept, signed)
	f.INCQ(i)
	f.CMPQ(i, left)
	f.JEQ(f.to("last"))
	f.CMPQ(i, imm8(4))
	f.JNE(f.to("element"))
	f.label("last")
	f.note("from the x to the n, where SI has arrived in the table, and back")
	f.XCHGQ(d, other)
	f.XORL(imm8(1), signed.As32())
	f.JNE(f.to("half"))
	f.MOVQ(d, xs)
	f.ADDQ(imm8(8), digits)
	f.SUBQ(imm8(4), left)
	f.JGT(f.to("four"))
	f.RET()
}
