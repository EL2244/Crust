package main

import (
	"slices"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// ordered writes a piece in the given order, and returns its instructions, or what stopped the generator.
func ordered(order, remain []int, write func(f *file)) (text []string, stop any) {
	defer func() { stop = recover() }()
	f := x86File()
	f.forIFMA, orders["test"] = true, order
	f.timed("test", remain, func() { write(f) })
	for _, line := range strings.Split(f.String(), "\n")[1:] {
		text = append(text, strings.TrimSpace(line))
	}
	return text[:len(text)-1], nil
}

// TestNeeds exchanges the last two instructions of each piece.
func TestNeeds(t *testing.T) {
	for name, c := range map[string]struct {
		free  bool
		write func(f *file)
	}{
		"read after write":    {false, func(f *file) { f.VPADDQ(Y0, Y1, Y2); f.VPADDQ(Y2, Y1, Y3) }},
		"write after read":    {false, func(f *file) { f.VPADDQ(Y0, Y1, Y2); f.VPADDQ(Y3, Y1, Y0) }},
		"write after write":   {false, func(f *file) { f.VPADDQ(Y0, Y1, Y2); f.VPADDQ(Y3, Y1, Y2) }},
		"apart":               {true, func(f *file) { f.VPADDQ(Y0, Y1, Y2); f.VPADDQ(Y0, Y1, Y3) }},
		"another width":       {false, func(f *file) { f.VPXORQ(X2, X2, X2); f.VPADDQ(Z2, Z1, Z3) }},
		"part of a register":  {false, func(f *file) { f.MOVL(I32(1), EAX); f.MOVBQSX(AL, RBX) }},
		"base of an address":  {false, func(f *file) { f.LEAQ(at(1, RDI), RAX); f.VPADDQ(at(0, RAX), Y0, Y1) }},
		"base of a store":     {false, func(f *file) { f.LEAQ(at(1, RDI), RAX); f.VMOVDQU64(Y0, at(0, RAX)) }},
		"mask":                {false, func(f *file) { f.VPMOVQ2M(Y0, K1); f.VPADDQ(Y1, Y2, K1, Y3) }},
		"under a mask":        {false, func(f *file) { f.VPADDQ(Y0, Y1, Y3); f.VPADDQ(Y1, Y2, K1, Y3) }},
		"products, one sum":   {true, func(f *file) { f.VPMADD52LUQ(Y0, Y1, Y2); f.VPMADD52HUQ(Y3, Y4, Y2) }},
		"the sum as a factor": {false, func(f *file) { f.VPMADD52LUQ(Y0, Y1, Y2); f.VPMADD52LUQ(Y2, Y4, Y2) }},
		"the sum read first":  {false, func(f *file) { f.VPMADD52LUQ(Y0, Y1, Y2); f.VPADDQ(Y2, Y1, Y3); f.VPMADD52LUQ(Y0, Y1, Y2) }},
		"the sum begun first": {false, func(f *file) { f.VPXORQ(Y2, Y2, Y2); f.VPMADD52LUQ(Y0, Y1, Y2) }},
		"the sum read last":   {false, func(f *file) { f.VPMADD52LUQ(Y0, Y1, Y2); f.VPMADD52LUQ(Y0, Y3, Y2); f.VPADDQ(Y2, Y1, Y4) }},
		"load after store":    {false, func(f *file) { f.VMOVDQU64(Y0, at(0, RDI)); f.VPBROADCASTQ(at(3, RDI), Y1) }},
		"load behind a store": {true, func(f *file) { f.VMOVDQU64(Y0, at(0, RDI)); f.VPBROADCASTQ(at(4, RDI), Y1) }},
		"store after load":    {false, func(f *file) { f.VPADDQ(at(0, RDI), Y0, Y1); f.MOVQ(RAX, at(3, RDI)) }},
		"a wide store":        {false, func(f *file) { f.VMOVDQU64(Z0, at(0, RDI)); f.VMOVDQU64(Y1, at(7, RDI)) }},
		"one word spread":     {true, func(f *file) { f.MOVQ(RAX, at(1, RDI)); f.VPADDQ_BCST(at(0, RDI), Y0, Y1) }},
		"flags":               {false, func(f *file) { f.CMPQ(RAX, RBX); f.CMOVQCS(RCX, RDX) }},
		"flags spoilt before": {false, func(f *file) { f.CMPQ(RAX, RBX); f.CMOVQCS(RCX, RDX); f.ADDQ(RAX, RBX) }},
		"flags not read":      {true, func(f *file) { f.ADDQ(RAX, RBX); f.SUBQ(RAX, RCX) }},
		"flags kept":          {true, func(f *file) { f.CMPQ(RAX, RBX); f.CMOVQCS(RCX, RDX); f.LEAQ(at(1, RAX), RBX) }},
		"two chains":          {true, func(f *file) { f.XORL(EAX, EAX); f.ADCXQ(RBX, RCX); f.ADOXQ(RBX, RDX) }},
		"one chain":           {false, func(f *file) { f.ADCXQ(RBX, RCX); f.ADCXQ(RBX, RDX) }},
		"the other chain":     {false, func(f *file) { f.ADOXQ(RBX, RCX); f.ADOXQ(RBX, RDX) }},
		"both flags cleared":  {false, func(f *file) { f.XORL(EAX, EAX); f.ADOXQ(RBX, RDX) }},
		"the carry kept":      {true, func(f *file) { f.ADDQ(RAX, RBX); f.DECQ(RSI); f.ADCQ(RAX, RCX) }},
		"the sign spoilt":     {false, func(f *file) { f.CMPQ(RAX, RBX); f.CMOVQLT(RCX, RDX); f.DECQ(RSI) }},
		"the hidden factor":   {false, func(f *file) { f.MOVQ(RAX, RDX); f.MULXQ(RBX, RCX, RSI) }},
		"an index, a store":   {false, func(f *file) { f.VMOVDQU(Y0, at(0, RDI).Idx(RAX, 4)); f.VMOVDQU(at(40, RDI), Y1) }},
		"an index, a load":    {false, func(f *file) { f.VMOVDQU(at(0, RDI).Idx(RAX, 4), Y0); f.VMOVDQU(Y1, at(40, RDI)) }},
		"an index, two loads": {true, func(f *file) { f.VMOVDQU(at(0, RDI).Idx(RAX, 4), Y0); f.VMOVDQU(at(0, RDI), Y1) }},
		"before a call":       {false, func(f *file) { f.VPADDQ(Y0, Y1, Y2); f.CALL(unitAt("x")) }},
		"after a call":        {false, func(f *file) { f.CALL(unitAt("x")); f.VPADDQ(Y0, Y1, Y2) }},
	} {
		plain, _ := ordered(nil, nil, c.write)
		order := registersFrom(0, len(plain)+1) // without an order there is no first line to drop
		if _, stop := ordered(order, nil, c.write); stop != nil {
			t.Errorf("%s: %v", name, stop)
		}
		slices.Reverse(order[len(order)-2:])
		if _, stop := ordered(order, nil, c.write); (stop == nil) != c.free {
			t.Errorf("%s: %v", name, stop)
		}
	}
	spoilt := func(f *file) { f.ADDQ(RAX, RSI); f.CMPQ(RAX, RBX); f.CMOVQCS(RCX, RDX) }
	for _, order := range [][]int{{1, 0, 2}, {0, 1}, {0, 1, 1}} {
		if _, stop := ordered(order, nil, spoilt); stop == nil {
			t.Errorf("%v is taken", order)
		}
	}
	if _, stop := ordered([]int{-1, 0}, nil, func(f *file) { f.VPADDQ(Y0, Y1, Y2) }); stop == nil {
		t.Error("a pause is taken")
	}
	if _, stop := ordered([]int{0, -2}, nil, func(f *file) { f.VPADDQ(Y0, Y1, Y2); f.piece.sixteen = true }); stop == nil {
		t.Error("a move of 512 bits is taken")
	}
}

// TestRegisters has values that trade places, one that stays for the code behind, and moves that change their form.
func TestRegisters(t *testing.T) {
	text, stop := ordered([]int{2, 3, 0, 1, 4, 5}, []int{1}, func(f *file) {
		f.VMOVDQU64(at(0, RDI), Y20)
		f.VPADDQ(Y0, Y20, Y1)
		f.VMOVDQU(at(4, RDI), Y2)
		f.VPMADD52LUQ(Y0, Y0, Y2)
		f.VPANDQ(Y2, Y2, Y2)
		f.VPTERNLOGQ(imm8(1), Y2, Y2, Y1)
	})
	want := []string{"vmovdqu64 32(%rdi), %ymm16", "vpmadd52luq %ymm0, %ymm0, %ymm16", "vmovdqu 0(%rdi), %ymm1",
		"vpaddq %ymm0, %ymm1, %ymm1", "vpandq %ymm16, %ymm16, %ymm16", "vpternlogq $1, %ymm16, %ymm16, %ymm1"}
	if stop != nil || !slices.Equal(text, want) {
		t.Errorf("%q, %v", text, stop)
	}
	var order []int
	for k := range 66 {
		order = append(order, k%33*2+k/33)
	}
	if _, stop := ordered(order, []int{}, func(f *file) {
		for k := range 33 {
			f.VMOVDQU64(at(4*k, RSI), Y0)
			f.VMOVDQU64(Y0, at(4*k, RDI))
		}
	}); stop == nil {
		t.Error("33 values at a time")
	}
	if _, stop := ordered([]int{1, 0}, []int{0}, func(f *file) { f.VMOVDQU64(Y0, at(0, RDI)); f.VPXORQ(Y0, Y0, Y0) }); stop == nil {
		t.Error("a value takes the register of one that is still read")
	}
}
