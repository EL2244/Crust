//go:build linux && !goexperiment.runtimesecret && !conditions

package fastp

import (
	"encoding/binary"
	"syscall"
	"testing"
)

const trap, getCPU = "\x00\x00\x20\xd4", 168 // BRK

func isCall(code *[15]byte) bool {
	w := binary.LittleEndian.Uint32(code[:])
	return w>>26 == 0x25 || w&0xfffffc1f == 0xd63f0000 // BL, BLR
}

// isAimed says whether this is a call or jump by a register.
func isAimed(code *[15]byte) bool {
	return binary.LittleEndian.Uint32(code[:])&0xffdffc1f == 0xd61f0000 // BR, BLR
}

// isFloating says whether this is in floating point on scalars, which is what the compiler writes. Moves do not count.
func isFloating(code *[15]byte) bool {
	w := binary.LittleEndian.Uint32(code[:])
	return w&0x5e000000 == 0x1e000000 && w&0x7f26fc00 != 0x1e260000 && w&0xff3ffc00 != 0x1e204000 && w&0xff201fe0 != 0x1e201000
}

func rules(*testing.T, []step) {} // TestSteps has them

var controls map[string]func(secret uint64)

// returns says where a function that has just been entered returns to.
func returns(_ int, r *syscall.PtraceRegs) uintptr { return uintptr(r.Regs[30]) }

func arguments(r *syscall.PtraceRegs) (a, b, c uintptr) {
	return uintptr(r.Regs[0]), uintptr(r.Regs[1]), uintptr(r.Regs[2])
}

// An observer keeps the operands of the instruction that set the flags.
type observer struct{ n, m uint64 }

// forNil returns the pointer that the instruction checks for nil, as MOVB (reg), R27, or zero.
func forNil(r *syscall.PtraceRegs, code *[15]byte) uintptr {
	if w := binary.LittleEndian.Uint32(code[:]); w&^(31<<5) == 0x3980001b && w>>5&31 < 31 {
		return uintptr(r.Regs[w>>5&31])
	}
	return 0
}

func (o *observer) see(_ int, r *syscall.PtraceRegs, code *[15]byte) step {
	w, s := binary.LittleEndian.Uint32(code[:]), step{r.Pc, r.Sp}
	x := func(shift int) uint64 { // register 31 is zero, or SP, which is shown anyway
		if i := w >> shift & 31; i < 31 {
			return r.Regs[i]
		}
		return 0
	}
	sized := func(shift int) uint64 { return x(shift) & (1<<(32<<(w>>31)) - 1) }
	switch {
	case w&0x3b000000 == 0x18000000: // load relative to the instruction
	case w&0x3b200c00 == 0x38200800: // load or store at base plus register
		s[2], s[3] = x(5), x(16)
		if w>>13&1 == 0 { // of which 32 bits count
			s[3] &= 1<<32 - 1
		}
	case w&0x0a000000 == 0x08000000: // any other load or store
		s[2] = x(5)
	case w&0x7fe0f800 == 0x1ac00800: // UDIV, SDIV
		s[2], s[3] = sized(5), sized(16)
	case w&0x7fe0f000 == 0x1ac02000: // shifts by a register
		s[2] = x(16) & 63
	case w&0x7e000000 == 0x34000000: // CBZ, CBNZ
		s[2] = sized(0)
	case w&0xff000010 == 0x54000000: // B.cond
		s[2], s[3] = o.n, o.m
	case w&0x3f800000 == 0x31000000, w&0x7f800000 == 0x72000000: // ADDS, SUBS, ANDS with a constant
		o.n, o.m = sized(5), 0
	case w&0x3f000000 == 0x2b000000, w&0x7f000000 == 0x6a000000, w&0x3fe00000 == 0x3a000000: // with a register; ADCS, SBCS
		o.n, o.m = sized(5), sized(16)
	case w&0x3fe00000 == 0x3a400000: // CCMP, CCMN: after an earlier comparison
		if o.n, o.m = o.n*31+sized(5), o.m*31; w>>11&1 == 0 {
			o.m += sized(16)
		}
	case w&0x9e000000 == 0x84000000:
		panic("loads and stores of SVE are not decoded")
	}
	return s
}
