package main

import (
	"testing"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// ifmaFile is within the text for IFMA.
func ifmaFile() *file {
	f := x86File()
	f.forIFMA = true
	return f
}

func TestGnu(t *testing.T) {
	f := x86File()
	f.unit = "u"
	for want, write := range map[string]func(){
		"addq %rax, %r8":                          func() { f.ADDQ(RAX, R8) },
		"leal (%r9,%r11,2), %r9d":                 func() { f.LEAL(ptr(R9).Idx(R11, 2), R9L) },
		"cmpb %r9b, %sil":                         func() { f.CMPB(SIB, R9B) },
		"shrq %cl, %rax":                          func() { f.SHRQ(CL, RAX) },
		"shrdq $6, %rbp, %rbx":                    func() { f.SHRQ(imm8(6), RBP, RBX) },
		"movzwl %r11w, %eax":                      func() { f.MOVWLZX(R11W, EAX) },
		"movq 8(,%rsi,1), %rax":                   func() { f.MOVQ(at(1, RSI), RAX) },
		"movq %rax, 0(%rsi)":                      func() { f.MOVQ(RAX, at(0, RSI)) },
		"movq $-1, (%rsp)":                        func() { f.MOVQ(I32(-1), ptr(RSP)) },
		"kmovw %eax, %k1":                         func() { f.KMOVW(EAX, K1) },
		"vpsrlq $3, 8(%rdx){1to4}, %ymm5{%k4}{z}": func() { f.VPSRLQ_BCST_Z(imm8(3), at(1, RDX), K4, Y5) },
		"vpternlogq $234, %zmm1, %zmm2, %zmm31":   func() { f.VPTERNLOGQ(imm8(234), Z1, Z2, Z31) },
		"vpshufd $0x0e, %xmm1, %xmm2":             func() { f.VPSHUFD(U8(14), X1, X2) },
		"{vex3} vpaddq %ymm8, %ymm1, %ymm2":       func() { f.VPADDQ(Y8, Y1, Y2) },
		"je Lu_out":                               func() { f.JEQ(f.to("out")) },
	} {
		write()
		if got := gnu(f.take()[0]); got != want {
			t.Errorf("%s: %s", want, got)
		}
	}
	for text, plain := range map[string]bool{"movq 8(%rsi), %rax": true, "movzbl (%r9), %eax": true, "movq 8(,%rsi,1), %rax": false,
		"movq %rax, 8(%rsi)": false, "movq Lconstants+8(%rip), %rax": false, "movq 8(%rsi), %xmm0": false} {
		if plainLoad.MatchString(text) != plain {
			t.Error(text)
		}
	}
}

// put keeps the order when instructions are followed, and a code without a unit stops the process.
func TestOrder(t *testing.T) {
	f, order := x86File(), ""
	f.follow = func(i *ir.Instruction) { order += i.Opcode + " " }
	f.INCQ(RAX)
	second := f.take()[0]
	f.DECQ(RAX)
	if f.put(second, ""); order != "DECQ INCQ " {
		t.Error(order)
	}
	f = x86File()
	if execute(f, x86Field{}, "MUL"); f.String() != "\tud2\n" {
		t.Error(f)
	}
}

func TestRefusedInstructions(t *testing.T) {
	stepped := ptr(RSI).Idx(RCX, 8)
	for _, c := range []struct {
		why   string
		write func(f *file)
	}{
		{"a plain load", func(f *file) { f.POPQ(RAX) }},
		{"an indirect jump", func(f *file) { f.JMP(at(1, RSI)) }},
		{"an indirect jump", func(f *file) { f.JMP(RAX) }},
		{"a stepped load", func(f *file) { f.ADDQ(stepped, RAX) }},
		{"a stepped load", func(f *file) { f.CMOVQEQ(stepped, RAX) }},
		{"a stepped load", func(f *file) { f.VMOVQ(stepped, X0) }},
		{"bad operands", func(f *file) { f.ADDL(RAX, EBX) }},
		{"a high byte", func(f *file) { f.MOVB(AH, BL) }},
		{"another type", func(f *file) { f.ADDW(U16(1), BX) }},
		{"not on all cores", func(f *file) { f.VPADDQ(Y0, Y1, Y16) }},
		{"not on all cores", func(f *file) { f.VMOVDQU(Y16, ptr(RSI)) }},
		{"not on all cores", func(f *file) { f.VPSRLQ(imm8(6), ptr(RSI), Y0) }},
		{"not on all cores", func(f *file) { f.KMOVW(EAX, K1) }},
		{"not on all cores", func(f *file) { f.PADDQ(X0, X1) }},
		{"not on all cores", func(f *file) { f.other("PREFETCHW", ptr(RSI)) }},
		{"not on all cores", func(f *file) { f.line("#ifndef FASTP_NO_IFMA"); f.VPOPCNTQ(Y0, Y1) }},
		{"not on all cores", func(f *file) { f.line("#ifndef FASTP_NO_IFMA"); f.line("#endif\nL:"); f.VPROLQ(imm8(1), Y0, Y0) }},
		{"others lacks", func(f *file) { f.other("VPROLQ") }},
		{"extended by its sign", func(f *file) { f.ADDQ(I8(-1), RAX) }},
		{"registers of 64 bits", func(f *file) { f.MOVL(ptr(EDX), EAX) }},
		{"registers of 64 bits", func(f *file) { f.VMOVDQU(ptr(RSI).Idx(EBX, 1), X0) }},
		{"more than a symbol", func(f *file) { f.LEAQ(word(1).Idx(RAX, 1), RAX) }},
		{"more than a symbol", func(f *file) { f.LEAQ(codeAt("Lx").Offset(8), RAX) }},
		{"SP as an index", func(f *file) { f.MOVQ(at(1, RSP), RAX) }},
		{"another type", func(f *file) { f.JMP(Rel(2)) }},
		{"the suffix", func(f *file) { f.forIFMA = true; f.VADDPD_RN_SAE(Z0, Z0, Z0) }},
		{"only instructions", func(f *file) { f.Label("x") }},
		{"only instructions", func(f *file) { f.Function("x") }},
		{"not 32 bits", func(f *file) { imm32(1 << 31) }},
		{"not a byte", func(f *file) { imm8(256) }},
		{"not a byte", func(f *file) { imm8(-1) }},
	} {
		refuses(t, c.why, func() {
			f := x86File()
			c.write(f)
			f.flush()
		})
	}
}
