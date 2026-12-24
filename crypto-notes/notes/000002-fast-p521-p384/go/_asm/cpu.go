package main

import (
	. "github.com/mmcloughlin/avo/build"
	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// cpu writes cpu_amd64.s, which serves all processors.
func cpu() {
	drainSlowly()
	cpuModel()
	drain()
	zeroRegisters()
}

func cpuModel() {
	implement("cpuModel")
	XORL(EAX, EAX)
	CPUID()
	MOVL(EBX, addr(Return("vendor")))
	MOVL(U32(1), EAX)
	CPUID()
	MOVL(EAX, addr(Return("model")))
	RET()
}

// drain fetches its argument by SSE, since it also runs without AVX-512, and after its stores, like any address.
func drain() {
	const n = 80
	implement("drain")
	Comment("80 stores of zero from a register to its frame, and one to w (cpu_amd64.go)")
	frame := AllocLocal(8 * n)
	XORL(ECX, ECX)
	for i := n - 1; i >= 0; i-- {
		MOVQ(RCX, frame.Offset(8*i))
	}
	MOVQ(addr(Param("w")), X0)
	MOVQ(X0, RAX)
	MOVQ(RCX, Mem{Base: RAX})
	RET()
}

// drainSlowly fetches its argument first. Its loop starts on a line of the cache.
func drainSlowly() {
	const n = 64
	implement("drainSlowly")
	Comment("64 stores of zero to its frame, in a loop, and one to w (cpu_amd64.go)")
	frame := AllocLocal(8 * n)
	MOVQ(addr(Param("w")), X0)
	MOVQ(X0, RAX)
	MOVL(U32(n), ECX)
	Instruction(&ir.Instruction{Opcode: "PCALIGN", Operands: []Op{U8(64)}}) // avo has no name for it
	Label("store")
	MOVQ(U32(0), frame.Idx(RCX, 8).Offset(-8))
	DECL(ECX)
	JNZ(LabelRef("store"))
	MOVQ(U32(0), Mem{Base: RAX})
	RET()
}

// In zeroRegisters no write has more than 128 bits: one of 512 would lower the clock, and a write of X16 zeroes all of
// Z16 (chapter 13). VZEROUPPER keeps the flags, and KXORW zeroes all 64 bits.
func zeroRegisters() {
	implement("zeroRegisters")
	Comment("Zeroing X16 to X31 clears all of Z16 to Z31. VZEROUPPER clears registers 0 to 15 but for their low 128 bits.")
	CMPQ(addr(Param("level")), U8(1))
	JLT(LabelRef("sse"))
	VZEROUPPER()
	JEQ(LabelRef("sse"))
	for _, r := range Y[16:] {
		acc(VPXORQ, r.AsX(), r.AsX())
	}
	for _, k := range []Register{K0, K1, K2, K3, K4, K5, K6, K7} {
		KXORW(k, k, k)
	}

	Label("sse")
	for _, r := range Y[:16] {
		PXOR(r.AsX(), r.AsX())
	}
	for _, r := range []Register{EAX, EBX, ECX, EDX, ESI, EDI, R8L, R9L, R10L, R11L, R12L, R13L, R15L} {
		XORL(r, r)
	}
	RET()
}
