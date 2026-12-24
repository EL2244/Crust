//go:build !purego

package fastp

import (
	"bytes"
	"encoding/binary"
	"os"
	"reflect"
	"runtime"
	"testing"
	"unsafe"

	"fastp/internal/checkasm"

	"golang.org/x/sys/cpu"
)

const bp, r14 = 5, 14

// Whatever the registers hold, zeroRegisters leaves zeros in those of its level, keeps the others, and sets the flags.
func TestZeroRegisters(t *testing.T) {
	if vectorLevel < 2 {
		lacks(t, "ifma", "no AVX-512")
	}
	entry, r := checkasm.Entry("fastp.zeroRegisters"), seeded(t)
	for range 20 {
		for level := range 3 {
			before := checkasm.Filled(r.Uint64)
			got := checkasm.Call(entry, before, uintptr(level))
			var want checkasm.State
			want.General[4], want.General[bp], want.General[r14], want.Flags = uint64(entry), uint64(entry), before.General[r14], 0x44
			for i := range want.Vector {
				for j := range want.Vector[i] {
					if level == 0 && j >= 2 || level < 2 && i >= 16 {
						want.Vector[i][j], want.Masks[i%8] = before.Vector[i][j], before.Masks[i%8]&0xffff
					}
				}
			}
			if got.Flags &= 0x8c5; *got != want {
				t.Fatalf("level %d: %x", level, *got)
			}
		}
	}
}

// These functions do not begin with a check of the stack: CMPQ SP or R12, 16(R14).
func TestNoSplit(t *testing.T) {
	for i, f := range []any{clearRegisters, (*planes).mul, (*planes).products, (*planes).sqr, (*planes).add, (*planes).sub, (*planes).mov} {
		entry := reflect.ValueOf(f).Pointer()
		if code := *(**[16]byte)(unsafe.Pointer(&entry)); bytes.Contains(code[:], []byte{0x3b, 0x66, 0x10}) {
			t.Error("function ", i, " checks the stack")
		}
	}
}

// The products wait for the flags of MXCSR: LDMXCSR (SP), LFENCE. Its place is written first: MOVL $0x1fbf, (SP), STMXCSR (SP).
func TestFenceAfterFlags(t *testing.T) {
	if runtime.GOOS == "netbsd" {
		t.Skip("the AVX2 units are not linked")
	} else if counted {
		t.Skip("the jumps are rewritten")
	}
	units := multipliers()
	if len(units) < 18 {
		t.Error("too few units: ", units)
	}
	for _, name := range units {
		entry := checkasm.Entry("fastp." + name)
		code, _, _ := bytes.Cut((*(**[256]byte)(unsafe.Pointer(&entry)))[:], []byte("\xc5\xf8\x77")) // up to VZEROUPPER, the unit's end
		// MOVL $0x1fbf, STMXCSR, MOVL to AX, ORL $0x3f, CMPL with AX, JEQ over LDMXCSR and LFENCE; no prefix widens the first
		at := bytes.Index(code, []byte("\xc7\x04\x24\xbf\x1f\x00\x00\x0f\xae\x1c\x24\x8b\x04\x24\x83\x0c\x24\x3f\x3b\x04\x24\x74\x07\x0f\xae\x14\x24\x0f\xae\xe8"))
		if at < 1 || code[at-1] == 0x48 {
			t.Error(name)
		}
	}
}

// throughCheckasm has the units of f called with words from next in all registers. They have to keep BP, R14 and R15 and
// clear the upper halves, and scan the masks made from digits.
func throughCheckasm(t *testing.T, f *planes, next func() uint64) {
	type u = uintptr
	type p = unsafe.Pointer
	unit := func(name string) func(w *space, args ...uintptr) {
		entry := checkasm.Entry("fastp." + name + map[int]string{8: "384", 11: "521"}[len(f.at)])
		return func(w *space, args ...uintptr) {
			before := checkasm.Filled(next)
			s := checkasm.Call(entry, before, append([]uintptr{u(p(w))}, args...)...)
			for _, v := range s.Vector[:16] {
				if [6]uint64(v[2:]) != [6]uint64{} {
					t.Fatal(name, " leaves upper halves")
				}
			}
			if s.General[bp] != uint64(entry) || [2]uint64(s.General[r14:]) != [2]uint64(before.General[r14:]) {
				t.Fatal(name, " changes BP, R14 or R15")
			}
			if name == "scan" && s.Masks[1]|s.Masks[2] != 0 {
				t.Fatal(name, " leaves masks")
			}
		}
	}
	products := func(name string) func(w *space, d, a, b, n, period int, pace uint64) {
		call := unit(name)
		return func(w *space, d, a, b, n, period int, pace uint64) {
			call(w, u(d), u(a), u(b), u(n), u(period), u(pace))
		}
	}
	runs := func(name string) func(w *space, d, a, b, n int, last uint64) {
		call := unit(name)
		return func(w *space, d, a, b, n int, last uint64) { call(w, u(d), u(a), u(b), u(n), u(last)) }
	}
	move, scan, double, g := unit("move"), unit("scan"), unit("double"), &f.units
	if g.mul, g.sum, g.steps = products("mul"), runs("sum"), runs("steps"); g.wide != nil {
		g.wide = products("wide")
	}
	g.move = func(w *space, d, b, n, step int) { move(w, u(d), u(b), u(n), u(step)) }
	g.scan = func(w *space, d, a int, digits []uint16, t []uint64) {
		scan(w, u(d), u(a), u(p(&digits[0])), u(len(digits)), 0, u(p(&t[0])), u(len(t)))
	}
	g.double = func(w *space, d, n int, pace uint64) { double(w, u(d), u(n), u(pace)) }
}

// With a feature turned off, as on processors that lack it, the choice of units and of registers to clear follows.
func TestChoiceWithout(t *testing.T) {
	level := 0
	if x := cpu.X86; x.HasAVX512F && x.HasAVX512VL {
		level = 2
	} else if x.HasAVX {
		level = 1
	}
	if TestChoice(t); vectorLevel != level {
		t.Error("level ", vectorLevel)
	}
	if os.Getenv("FASTP_CHILD") != "" {
		return
	}
	for _, off := range []string{"avx", "avx2", "bmi1", "bmi2", "avx512f", "avx512bw", "avx512dq", "avx512vl", "avx512vbmi2", "avx512ifma", "avx512f=off,cpu.avx"} {
		if out, err := child("TestChoiceWithout", "cpu."+off+"=off"); err != nil {
			t.Errorf("without %s: %s", off, out)
		}
	}
}

func TestIntel(t *testing.T) {
	// Penryn, Cascade Lake, Emerald Rapids; generic models of QEMU, Zhaoxin, Zen 2, Zen 3 twice
	for i, model := range []uint32{0x10676, 0x50657, 0xc06f2, 0x663, 0xf61, 0x60fb1, 0x107b5, 0x860f01, 0xa00f11, 0xa50f00} {
		if isIntel(genuineIntel, model) != (i < 3) || isIntel(authenticAMD, model) || isIntel(0, model) {
			t.Errorf("model %#x", model)
		}
	}
	if genuineIntel != binary.LittleEndian.Uint32([]byte("GenuineIntel")) || authenticAMD != binary.LittleEndian.Uint32([]byte("AuthenticAMD")) {
		t.Error("vendors")
	}
	if intel != isIntel(cpuModel()) {
		t.Error("intel is ", intel)
	}
}

// drain stores from a register, 80 times in a row, and reads its argument only then.
func TestDrainText(t *testing.T) {
	want := []byte{0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x80, 0x02, 0, 0, 0x31, 0xc9} // the frame; XORL CX, CX
	for at := 8 * 79; at >= 128; at -= 8 {
		want = append(want, 0x48, 0x89, 0x8c, 0x24, byte(at), byte(at>>8), 0, 0) // MOVQ CX, at(SP)
	}
	for at := byte(120); at > 0; at -= 8 {
		want = append(want, 0x48, 0x89, 0x4c, 0x24, at)
	}
	want = append(want, 0x48, 0x89, 0x0c, 0x24, 0xf3, 0x0f, 0x7e) // MOVQ CX, (SP); MOVQ w, X0
	if code := unsafe.Slice((*byte)(unsafe.Add(nil, checkasm.Entry("fastp.drain"))), len(want)); !bytes.Equal(code, want) {
		t.Errorf("%x", code)
	}
}

// drainSlowly reads its argument, and stores a constant 64 times in a loop that starts on a line of the cache.
func TestDrainSlowlyText(t *testing.T) {
	if counted {
		t.Skip("other jumps")
	}
	entry := checkasm.Entry("fastp.drainSlowly")
	code := unsafe.Slice((*byte)(unsafe.Add(nil, entry)), 64+13)
	head := []byte{0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0, 2, 0, 0, // the frame
		0xf3, 0x0f, 0x7e, 0x84, 0x24, 0x10, 2, 0, 0, 0x66, 0x48, 0x0f, 0x7e, 0xc0, // MOVQ w, X0; MOVQ X0, AX
		0xb9, 64, 0, 0, 0} // MOVL $64, CX
	loop := []byte{0x48, 0xc7, 0x44, 0xcc, 0xf8, 0, 0, 0, 0, 0xff, 0xc9, 0x75, 0xf3} // MOVQ $0, -8(SP)(CX*8); DECL CX; JNZ
	if entry%64 != 0 || !bytes.HasPrefix(code, head) || !bytes.Equal(code[64:], loop) {
		t.Errorf("%x: %x", entry, code)
	}
}

func TestDrainStores(t *testing.T) {
	if !drains() {
		t.Error("drain stores no zero")
	}
	if vectorLevel < 2 {
		lacks(t, "ifma", "BP is not checked: checkasm needs AVX-512")
	}
	for _, name := range []string{"drain", "drainSlowly"} {
		entry := checkasm.Entry("fastp." + name) // BP is saved just above the frame
		if s := checkasm.Call(entry, new(checkasm.State), address(new([64]uint64))); s.General[bp] != uint64(entry) {
			t.Error(name, " stores beyond its frame")
		}
	}
}
