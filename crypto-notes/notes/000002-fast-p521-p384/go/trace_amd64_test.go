//go:build linux && !goexperiment.runtimesecret && !conditions

package fastp

import (
	"encoding/binary"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"fastp/internal/checkasm"
)

const trap, getCPU = "\xcc", 309 // INT3

var masksAt = int(checkasm.MasksAt())

func isCall(code *[15]byte) bool {
	return code[0] == 0xe8 || code[0] == 0xff && code[1]>>3&7 == 2 || code[0] == 0x41 && code[1] == 0xff && code[2]>>3&7 == 2
}

// isAimed says whether this is a call or jump by a register or by memory.
func isAimed(code *[15]byte) bool {
	b := code[:]
	if b[0]&0xf0 == 0x40 {
		b = b[1:]
	}
	return b[0] == 0xff && (b[1]>>3&7 == 2 || b[1]>>3&7 == 4)
}

// isFloating says whether this is arithmetic, a comparison or a conversion in floating point.
func isFloating(code *[15]byte) bool {
	b := code[:]
	for b[0] == 0x66 || b[0] == 0xf2 || b[0] == 0xf3 || b[0]&0xf0 == 0x40 {
		b = b[1:]
	}
	table, op := byte(0), b[0]
	switch {
	case b[0] == 0xc5:
		table, op = 1, b[2]
	case b[0] == 0xc4:
		table, op = b[1]&3, b[3]
	case b[0] == 0x62:
		table, op = b[1]&3, b[4]
	case b[0] == 0x0f && (b[1] == 0x38 || b[1] == 0x3a):
		table, op = 2+b[1]>>1&1, b[2]
	case b[0] == 0x0f:
		table, op = 1, b[1]
	}
	return strings.IndexByte([]string{"\xd8\xd9\xda\xdb\xdc\xdd\xde\xdf", "*,-./QRSXYZ[\\]^_xyz{|}\xc2\xd0\xe6", "\x13,-BCLMNO", "\x08\x09\x0a\x0b\x1d&'@APQTUVWfg"}[table], op) >= 0 &&
		!(table == 2 && (op == ',' || op == '-') && b[0] != 0x62) || // VMASKMOV
		table == 2 && op >= 0x96 && op < 0xc0 && op&15 >= 6 // FMA
}

// rules checks what the text of the units does not show: within a call of a unit, no load of eight bytes or less moves
// over data (secrets.go).
func rules(t *testing.T, steps []step) {
	small := regexp.MustCompile(`^\t([A-KM-OQ-UW-Z]|VPBROADCAST|VBROADCASTS|VMOV[DQ] |VMOV[LH]P|VMOVDDUP.*X\d+$|VPINSR|V\S+\.BCST|VPMOV[SZ]X(B[DQ]|WQ|...*X\d+$))`)
	source := regexp.MustCompile(`\(\w+\)(?:\(\w+\*(\d)\))?,`)
	texts, scales, places := map[string][]string{}, map[uint64]uint64{}, map[uint64]uint64{}
	_, here, _, _ := runtime.Caller(0)
	for _, s := range steps {
		f := runtime.FuncForPC(uintptr(s[0]))
		if f.Entry() == uintptr(s[0]) && strings.Contains(f.Name(), ".") { // not a subroutine
			clear(places)
		}
		scale, known := scales[s[0]]
		if file, n := f.FileLine(uintptr(s[0])); !known && strings.HasSuffix(file, "_amd64.s") && strings.HasPrefix(file, filepath.Dir(here)) {
			if file = filepath.Base(file); texts[file] == nil {
				text, _ := os.ReadFile(file)
				control, _ := os.ReadFile("internal/checkasm/" + file)
				texts[file] = strings.Split(string(text)+string(control), "\n")
			}
			if n > len(texts[file]) {
				t.Fatal("no text for ", line(s[0]))
			} else if m := source.FindStringSubmatch(texts[file][n-1]); m != nil && small.MatchString(texts[file][n-1]) {
				scale = uint64((m[1] + "1")[0] - '0')
			}
		}
		scales[s[0]] = scale
		if at := s[2] + s[3]*scale; scale != 0 && at-s[0]+1<<30 > 1<<31 { // constants lie beside the code
			if places[s[0]] != 0 && places[s[0]] != at {
				t.Error("a short load moves, against a rule, at ", line(s[0]))
				scales[s[0]] = 0
			}
			places[s[0]] = at
		}
	}
}

var controls = map[string]func(secret uint64){
	"control, move": func(secret uint64) { checkasm.Choose(&secret, secret&1) },
	"control, step": func(secret uint64) { checkasm.Sum(&[]uint64{1, 2, 3}[0], 3) },
}

func peek(pid int, at uint64) uint64 {
	var b [8]byte
	_, _ = syscall.PtracePeekData(pid, uintptr(at), b[:])
	return binary.LittleEndian.Uint64(b[:])
}

// returns says where a function that has just been entered returns to.
func returns(pid int, r *syscall.PtraceRegs) uintptr { return uintptr(peek(pid, r.Rsp)) }

func arguments(r *syscall.PtraceRegs) (a, b, c uintptr) {
	return uintptr(r.Rax), uintptr(r.Rbx), uintptr(r.Rcx)
}

// forNil returns the pointer that the instruction checks for nil, as TESTB AL, (reg), or zero.
func forNil(r *syscall.PtraceRegs, code *[15]byte) uintptr {
	x := [16]uint64{r.Rax, r.Rcx, r.Rdx, r.Rbx, r.Rsp, r.Rbp, r.Rsi, r.Rdi, r.R8, r.R9, r.R10, r.R11, r.R12, r.R13, r.R14, r.R15}
	b, high := code[:], byte(0)
	if b[0] == 0x41 {
		b, high = b[1:], 8
	}
	if b[0] == 0x84 && (b[1] < 8 || b[1] == 0x45 && b[2] == 0) {
		return uintptr(x[high+b[1]&7])
	}
	return 0
}

// An observer keeps the operands of the instruction that set the flags: two registers, or one and an address.
type observer struct {
	a, b, at, mask uint64
	unknown        bool
}

// see decodes prefixes, opcode, ModRM, SIB and displacement.
func (o *observer) see(pid int, r *syscall.PtraceRegs, code *[15]byte) step {
	x := [16]uint64{r.Rax, r.Rcx, r.Rdx, r.Rbx, r.Rsp, r.Rbp, r.Rsi, r.Rdi, r.R8, r.R9, r.R10, r.R11, r.R12, r.R13, r.R14, r.R15}
	s, b, width := step{r.Rip, r.Rsp}, code[:], 32
	for ; b[0] == 0x66 || b[0] == 0xf2 || b[0] == 0xf3 || b[0] == 0xf0 || b[0] == 0x64 || b[0] == 0x2e; b = b[1:] {
		if b[0] == 0x66 {
			width = 16
		}
	}
	var rex, table byte // 0100WRXB; 0, or 1 to 3 for 0F, 0F 38, 0F 3A
	if b[0]&0xf0 == 0x40 {
		rex, b = b[0], b[1:]
	}
	vector := b[0] == 0xc4 || b[0] == 0xc5 || b[0] == 0x62
	switch {
	case b[0] == 0xc5: // VEX, two bytes
		table, b = 1, b[2:]
	case b[0] == 0xc4: // VEX, three bytes
		rex, table, b = ^b[1]>>5, b[1]&3, b[3:]
	case b[0] == 0x62: // EVEX
		rex, table, b = ^b[1]>>5, b[1]&3, b[4:]
	case b[0] == 0x0f && (b[1] == 0x38 || b[1] == 0x3a):
		table, b = 2+b[1]>>1&1, b[2:]
	case b[0] == 0x0f:
		table, b = 1, b[1:]
	}
	op, mod, reg, rm := b[0], b[1]>>6, b[1]>>3&7, b[1]&7
	in := func(t, lo, hi byte) bool { return t == table && lo <= op && op <= hi }
	// Flags from r/m and a register, or from r/m alone.
	two := in(0, 0, 0x3f) && op&7 < 4 || in(0, 0x84, 0x85) || in(1, 0xb0, 0xb1) || in(1, 0xc0, 0xc1)
	counts := in(1, 0xb8, 0xb8) || in(1, 0xbc, 0xbd)
	one := in(0, 0x80, 0x83) || in(0, 0xc0, 0xc1) || in(0, 0xd0, 0xd3) || in(0, 0xf6, 0xf7) && reg != 2 || in(0, 0xfe, 0xff) && reg < 2 ||
		counts && !vector
	if rex&8 != 0 {
		width = 64
	} else if op&1 == 0 && !counts {
		width = 8 // where it matters
	}
	switch {
	case in(0, 0x70, 0x7f) || in(1, 0x80, 0x8f): // Jcc
		if s[2], s[3] = o.a&o.mask, o.b&o.mask; o.unknown {
			panic("a branch on flags that are not decoded at " + line(r.Rip))
		} else if o.at != 0 {
			s[2] = peek(pid, o.at) & o.mask
		}
		return s
	case in(0, 0xaa, 0xab): // STOS
		return step{r.Rip, r.Rsp, 0, r.Rdi, r.Rcx}
	case in(0, 0xa4, 0xa7) || in(0, 0xac, 0xaf): // other strings
		return step{r.Rip, r.Rsp, r.Rsi, r.Rdi, r.Rcx}
	case in(0, 0xf6, 0xf7) && reg >= 6 && mod == 3: // division
		return step{r.Rip, r.Rsp, r.Rax, r.Rdx, x[rm|rex&1<<3]}
	case in(0, 0xf6, 0xf7) && reg >= 6, in(0, 0xd7, 0xd7), in(0, 0xe0, 0xe3), in(2, 0x90, 0x93), in(2, 0xa0, 0xa3),
		table == 1 && op&0xe7 == 0xa3 && mod != 3, code[0] == 0x67, (one || two) && width == 8 && rex == 0 && (two && reg > 3 || mod == 3 && rm > 3):
		panic("a division by memory, XLAT, LOOP, a gather, a scatter, a test of a bit in memory, a 32-bit address, or AH to BH at " + line(r.Rip))
	case in(0, 0, 0x3f) && op&6 == 4, in(0, 0xa8, 0xa9): // flags from RAX
		*o = observer{a: r.Rax, mask: 1<<width - 1}
		return s
	case table == 1 && op&0xe7 == 0xa3, in(1, 0xba, 0xba): // from one bit, which the way shows
		*o = observer{}
	case in(0, 0x69, 0x6b) && op != 0x6a, in(1, 0x2e, 0x2f), in(1, 0x98, 0x99) && vector, in(1, 0xa4, 0xa5), in(1, 0xac, 0xaf),
		in(2, 0x0e, 0x0f) && vector, in(2, 0x17, 0x17), in(2, 0xf2, 0xf3), in(2, 0xf5, 0xf7) && (!vector || code[2]&3 == 0), in(3, 0x60, 0x63):
		o.unknown = true
	case one || two:
		if *o = (observer{a: x[rm|rex&1<<3], mask: 1<<width - 1}); two {
			o.b = x[reg|rex&4<<1]
		}
	}
	if in(1, 0x40, 0x4f) && !vector && mod != 3 { // CMOV from memory, which may skip the load
		s[4] = r.Eflags & 0x8c5
	}
	// Counts of shifts. The steps of the inversions give BZHI a secret index (README.md, Secrets); compiled code must not.
	if in(0, 0xd2, 0xd3) || in(1, 0xa5, 0xa5) || in(1, 0xad, 0xad) {
		s[4] = r.Rcx & 63
	} else if code[0] == 0xc4 && (in(2, 0xf7, 0xf7) || in(2, 0xf5, 0xf5) && code[2]&3 == 0 && !strings.Contains(line(r.Rip), ".s:")) {
		s[4] = x[^code[2]>>3&15] & 0xffff
	}
	if table == 0 && !(one || two || op == 0x63 || op == 0x69 || op == 0x6b || in(0, 0x86, 0x8c) || in(0, 0x8e, 0x8f) ||
		in(0, 0xc6, 0xc7) || in(0, 0xd8, 0xdf) || in(0, 0xf6, 0xf7) || op >= 0xfe) || in(1, 0x05, 0x0b) || in(1, 0x1f, 0x1f) || in(1, 0x30, 0x37) ||
		in(1, 0x77, 0x77) || in(1, 0xa0, 0xa2) || in(1, 0xa8, 0xaa) || in(1, 0xc8, 0xcf) || mod == 3 {
		return s // no ModRM, LEA, NOP, or no memory
	}
	if k := code[3] & 7; code[0] == 0x62 && k != 0 { // the mask chooses the words in memory
		var xsave [2048]byte
		area := syscall.Iovec{Base: &xsave[0], Len: 2048}
		if _, _, err := syscall.RawSyscall6(syscall.SYS_PTRACE, syscall.PTRACE_GETREGSET, uintptr(pid), 0x202, uintptr(unsafe.Pointer(&area)), 0, 0); err != 0 {
			panic(err)
		}
		s[4] = binary.LittleEndian.Uint64(xsave[masksAt+8*int(k):])
	}
	b, scale := b[2:], byte(0)
	if rm == 4 { // SIB
		if index := b[0]>>3&7 | rex&2<<2; index != 4 {
			s[3] = x[index]
		}
		rm, scale, b = b[0]&7, b[0]>>6, b[1:]
	}
	if mod != 0 || rm != 5 {
		s[2] = x[rm|rex&1<<3]
	}
	if one || two { // a variable of the package, at a fixed place, counts as zero
		disp := [3]int64{0, int64(int8(b[0])), int64(int32(binary.LittleEndian.Uint32(b)))}[mod]
		o.a, o.at = 0, s[2]+s[3]<<scale+uint64(disp)
	}
	return s
}
