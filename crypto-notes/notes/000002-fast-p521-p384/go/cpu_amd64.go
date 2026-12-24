//go:build !purego

package fastp

import (
	"runtime"

	"golang.org/x/sys/cpu"
)

// _asm writes cpu_amd64.s: go generate -C _asm

// Go has no way to clear registers, to fill the store queue without a load, or to name the processor's model.
func init() {
	if cpu.X86.HasAVX512F && cpu.X86.HasAVX512VL {
		vectorLevel = 2
	} else if cpu.X86.HasAVX {
		vectorLevel = 1
	}
	clearRegisters, intel = zeroRegistersAmd, isIntel(cpuModel())
	if runtime.GOOS != "netbsd" { // whose signals corrupt the registers of AVX (go.dev/issue/80285)
		useAVX2()
		useIFMA() // the last that the processor runs is used
	}
}

var vectorLevel int // the argument of zeroRegisters

// zeroRegistersAmd has no check of the stack. A request to stop the goroutine makes such a check enter the runtime, which
// could save the secrets in the registers.
//
//go:nosplit
func zeroRegistersAmd() { zeroRegisters(vectorLevel) }

// zeroRegisters zeroes the general registers but SP, BP and R14, and the vector registers of SSE (level 0), AVX (1) or
// AVX-512 with its masks (2).
func zeroRegisters(level int)

// cpuModel returns EBX of leaf 0 and EAX of leaf 1 of CPUID, which x/sys/cpu does not export.
func cpuModel() (vendor, model uint32)

const genuineIntel, authenticAMD = 0x756e6547, 0x68747541 // their first four letters

// isIntel says whether these name Intel, family 6 and a model from 16 on. A virtual machine can show a Zen under the
// model of a core of Intel's, or under a generic model, which has family 15 or a lower number.
func isIntel(vendor, model uint32) bool {
	return vendor == genuineIntel && model>>8&0xf == 6 && model>>16 != 0
}

// drain pushes secrets out of the store queue, by 80 stores of zero. On Zen 3 and 4 a load at times appears to hand on
// what a place of the queue held before, also with speculative store bypass disabled, and an address made from that
// shows in the time (chapter 13). Number and form were chosen by timing on Zen 4. The stores go to the stack below the
// caller, and a last one to w, for the tests.
//
//go:noescape
func drain(w *uint64)

// drainSlowly makes 64 such stores in a loop. Deterministic nonces call it, except on Intel's cores (nonce.go).
//
//go:noescape
func drainSlowly(w *uint64)
