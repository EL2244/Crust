package main

import (
	. "github.com/mmcloughlin/avo/reg"
)

// chains writes TWICE and STEP in 512 bits, for cores with four such pipes (Zen 5); lanes is 8.
func (p *ifmaField) chains(f *file) {
	twice, step := twicePairs, stepPairs
	if paired = p.limbs() == 8; paired {
		twice, step = quadTwice, quadStep
	}
	f.begin(p.name+"step8", "STEP in 512 bits.")
	f.LFENCE()
	f.MOVQ(RDI, R9)
	f.MOVQ(RCX, R10)
	f.LEAQ(at(-2, RSI).Idx(RCX, 8), R11)
	f.LEAQ(at(-1, RDX).Idx(RCX, 8), R13)
	step(f)
	f.begin(p.name+"twice8", "TWICE in 512 bits. A fence stops a wrong path from narrow code (chapter 11).")
	f.LFENCE()
	firstAsks(f, "step8", "_last")
	f.MOVQ(RDI, R9)
	f.MOVQ(RCX, R10)
	twice(f)
	paired = false
}

// onZen sets the zero flag if PACE has WIDE and not SPACED, which Intel's wide calls have.
func onZen(f *file, pace Register) {
	if pace != EAX {
		f.MOVL(pace, EAX)
	}
	f.ANDL(imm8(layout("WIDE")|layout("SPACED")), EAX)
	f.CMPL(EAX, imm8(layout("WIDE")))
}

// ifChain goes on at the unit in 512 bits on Zen 5.
// Loops of fewer than least turns stay narrow: they would not earn the fetch of the code.
func ifChain(f *file, unit string, least int) {
	f.KMOVW(K0, EAX)
	onZen(f, EAX)
	if least == 0 {
		f.JEQ(unitAt(unit))
		return
	}
	f.JNE(f.to("narrow"))
	f.CMPQ(RCX, imm8(least))
	f.JAE(unitAt(unit))
	f.label("narrow")
}
