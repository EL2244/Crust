package main

import (
	"fmt"
	"regexp"
	"slices"
	"strconv"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A routine is a row of c/routines.h.
type routine struct {
	number, bits, stack int
	symbol, code, form  string
}

// routines are the rows for an architecture (ARM, X86, or OPEN for public numbers on x86-64) and a curve.
func routines(arch string, bits int) (list []routine) {
	in := ""
	rows := regexp.MustCompile(`#define ROUTINES_(\w+)|R\((\w+), (\d+), (\w+), (\w+), (\d+)\)`)
	number := 0
	for _, m := range rows.FindAllStringSubmatch(string(source("c/routines.h")), -1) {
		if m[1] != "" {
			in = m[1]
			continue
		}
		number++
		b, _ := strconv.Atoi(m[3])
		stack, _ := strconv.Atoi(m[6])
		if in == arch && b == bits {
			list = append(list, routine{number, b, stack, "fastp" + m[2], m[4], m[5]})
		}
	}
	return list
}

// plain says that a routine for x86-64 needs no AVX-512, so that the fields mulx and avx2 call it.
func (r routine) plain() bool {
	return strings.Contains(r.symbol, "adx") || strings.Contains(r.symbol, "avx2")
}

// plainUnits writes the units that those fields share.
func plainUnits(f *file) {
	for _, bits := range []int{384, 521} {
		f.line("#ifndef FASTP_NO_ASM%d", bits)
		routineUnit(f, "plain", bits)
		if bits == 521 {
			timesAVX2(f)
		}
		f.line("#endif")
	}
}

// The places in the scratch, in words: the scalar, the point and the result.
const scalarAt, pointWordsAt, resultAt = 48, 60, 96

// routineUnit writes the unit for BASE and TIMES on x86-64.
func routineUnit(f *file, kind string, bits int) {
	words := (bits + 63) / 64
	name := fmt.Sprint(kind, bits, "routine")
	f.begin(name, "BASE and TIMES; BX is 1 if there is a point. It lays the scalar and the point out in the scratch, calls routine",
		"CX of c/routines.h by the System V convention, and writes the coordinates as numbers below 2p. END clears the stack.")
	scratch(resultAt + 4*words + 1)
	if kind == "open" {
		f.note("the routine for TIMES follows that for BASE")
		f.ADDL(EBX, ECX)
	}
	f.note("WMUL leaves words here, which the routine would keep")
	clear32(f, RBP, R9, R10, R12, R13)
	f.note("the scalar, or 1 if a check has failed")
	r, step := y, 4
	if name == "plain384routine" { // as the field mulx384, it has no instruction on 256 bits (chapter 11)
		r, step = xmm, 2
	}
	f.VPBROADCASTQ(called(ok), r(0))
	f.MOVL(I32(1), EAX)
	f.VMOVQ(RAX, X2)
	f.VPANDN(r(2), r(0), r(2))
	for i := 0; i < 8; i += step {
		if f.VPAND(at(i, RSI), r(0), r(1)); i == 0 {
			f.VPOR(r(2), r(1), r(1))
		}
		f.VMOVDQU(r(1), at(scalarAt+i, R8))
	}
	f.VPAND(at(8, RSI), X0, X1)
	f.VMOVQ(X1, at(scalarAt+8, R8))
	f.TESTL(EBX, EBX)
	f.JEQ(f.to("ready"))
	for c := range 3 {
		from, to := c*slot, pointWordsAt+c*words
		if step == 2 {
			copyBytes(f, byteAt(from, RDX), at(to, R8), 48)
			continue
		} else if bits == 384 {
			f.VMOVDQU(byteAt(from, RDX), Y0)
			f.VMOVDQU(Y0, at(to, R8))
			f.VMOVDQU(byteAt(from+32, RDX), X0)
			f.VMOVDQU(X0, at(to+4, R8))
			continue
		}
		f.note("limbs of 58 bits")
		for i := range words {
			f.VMOVQ(byteAt(from+58*i/8, RDX), X0)
			f.VPSLLQ(imm8(6-58*i%8), X0, X0)
			f.VPSRLQ(imm8(6), X0, X0)
			f.VMOVQ(X0, at(to+i, R8))
		}
	}
	f.label("ready")
	if kind == "ifma" {
		f.note("BASE finds its text in the place of tables, and loads as many KiB as the top byte of CHOICE says")
		f.TESTL(EBX, EBX)
		f.JNE(f.to("loaded"))
		fetch(f, at(layout("CHOICE"), R14), R9)
		f.SHRQ(imm8(56), R9)
		f.SHLL(imm8(3), R9L)
		f.JEQ(f.to("loaded"))
		fetch(f, called(tables), RAX)
		f.CALL(unitAt("ahead"))
		f.label("loaded")
	}
	f.MOVQ(RDI, R12)
	f.SUBQ(imm8(8), RSP)
	f.line("\t.cfi_def_cfa_offset 16")
	f.LEAQ(at(resultAt, R8), RDI)
	f.LEAQ(at(scalarAt, R8), RSI)
	f.LEAQ(at(pointWordsAt, R8), RDX)
	if kind == "ifma" {
		f.note("of PACE, routines see the bits for their fences")
		f.KMOVW(K0, EAX)
		f.ANDL(imm32(layout("PACED")|map[int]int{521: layout("RUNS")}[bits]), EAX)
		f.KMOVW(EAX, K0)
	}
	list := slices.DeleteFunc(routines("X86", bits), func(r routine) bool {
		return r.plain() == (kind == "ifma")
	})
	if kind == "open" {
		list = routines("OPEN", bits)
	}
	choose(f, list, func(r routine) {
		if r.plain() || kind == "open" {
			f.line("\tcall L%s_ahead", r.symbol)
		}
		f.MOVL(imm32(r.stack/4096+1), EAX)
		f.CALL(unitAt("probe"))
		f.line("\tcall L%s", r.symbol)
		f.JMP(f.to("back"))
	})
	f.label("back")
	f.ADDQ(imm8(8), RSP)
	f.line("\t.cfi_def_cfa_offset 8")
	f.LEAQ(scratch(resultAt), RSI)
	f.MOVL(I32(3), ECX)
	f.label("coordinate")
	if step == 2 {
		copyBytes(f, at(0, RSI), at(0, R12), 48)
		f.VPXOR(X0, X0, X0)
		f.VMOVDQU(X0, at(6, R12))
		f.MOVQ(I32(0), at(8, R12))
	} else if bits == 384 {
		f.VMOVDQU(at(0, RSI), Y0)
		f.VMOVDQU(Y0, at(0, R12))
		f.VMOVDQU(at(4, RSI), X0) // which clears the upper half of Y0, for the words 6 and 7
		f.VMOVDQU(Y0, at(4, R12))
		f.MOVQ(I32(0), at(8, R12))
	} else {
		f.note("limbs below 2^62: what stands above bit 521 goes to the bottom, then one pass of carries")
		f.VMOVQ(at(8, RSI), X1)
		f.VPSRLQ(imm8(57), X1, X0)
		f.VPSLLQ(imm8(7), X1, X1)
		f.VPSRLQ(imm8(7), X1, X1)
		for i := range words {
			limb := X1
			if i < 8 {
				limb = X2
				f.VMOVQ(at(i, RSI), limb)
			}
			f.VPADDQ(limb, X0, X2)
			f.VPSRLQ(imm8(58), X2, X0)
			if i > 0 {
				f.VPSLLQ(imm8(64-6*i), X2, X4)
				f.VPOR(X4, X3, X3)
				f.VMOVQ(X3, at(i-1, R12))
			}
			f.VPSLLQ(imm8(6), X2, X3)
			f.VPSRLQ(imm8(6+6*i), X3, X3)
		}
		f.VMOVQ(X3, at(8, R12))
	}
	f.ADDQ(imm8(8*words), RSI)
	f.ADDQ(imm8(slot), R12)
	f.DECL(ECX)
	f.JNE(f.to("coordinate"))
	f.RET()
}

// choose runs the text for routine CX, which ends in a jump.
func choose(f *file, list []routine, text func(routine)) {
	var tree func(list []routine, lo, hi int) // CX is from lo on and below hi
	tree = func(list []routine, lo, hi int) {
		if len(list) > 1 {
			mid := len(list) / 2
			below := fmt.Sprint("below", list[mid].number)
			f.CMPL(ECX, imm8(list[mid].number))
			f.JB(f.to(below))
			tree(list[mid:], list[mid].number, hi)
			f.label(below)
			tree(list[:mid], lo, list[mid].number)
			return
		}
		if hi-lo > 1 {
			f.CMPL(ECX, imm8(list[0].number))
			f.JNE(f.to("unknown"))
		}
		text(list[0])
	}
	tree(list, 0, 256)
	f.label("unknown")
	f.UD2()
}

func ask(f *file) {
	f.begin("ask", "Asks for R9 pairs of lines from AX on.")
	f.label("pair")
	f.PREFETCHT1(ptr(RAX))
	f.PREFETCHT1(byteAt(64, RAX))
	f.SUBQ(I32(-128), RAX)
	f.DECL(R9L)
	f.JNE(f.to("pair"))
	f.RET()
}

// asks brings text in by loads, which a core cannot drop as it can prefetches.
func asks(f *file) {
	f.begin("ahead", "Loads from R9 pairs of lines from AX on. With prefetches alone, [k]G from memory took 1.7 times as long on Zen 5.")
	f.label("pair")
	f.VMOVD(ptr(RAX), X0)
	f.VMOVD(byteAt(64, RAX), X0)
	f.SUBQ(I32(-128), RAX)
	f.DECL(R9L)
	f.JNE(f.to("pair"))
	f.RET()
}

// probe touches the stack page by page, since the frame of a routine could step over a guard page.
func probe(f *file) {
	f.begin("probe", "Writes a zero to each of the AX pages below the stack pointer. Changes AX and R9.")
	f.MOVQ(RSP, R9)
	f.line("\t.cfi_def_cfa_register %%r9")
	f.label("page")
	f.SUBQ(I32(4096), RSP)
	f.MOVQ(I32(0), ptr(RSP))
	f.DECL(EAX)
	f.JNE(f.to("page"))
	f.MOVQ(R9, RSP)
	f.line("\t.cfi_def_cfa_register %%rsp")
	f.RET()
}
