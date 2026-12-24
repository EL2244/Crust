//go:build !purego

package fastp

import (
	"slices"
	"testing"

	"fastp/internal/checkasm"
)

// Whatever the registers hold, zeroRegistersArm leaves the same zeros and flags, and scanThree takes all from its
// arguments. Both keep R18, R28 and R29.
func TestABI(t *testing.T) {
	if !standard && Implementation() != "neon" && Implementation() != "sve2" {
		t.Error(Implementation())
	}
	r := seeded(t)
	for range 20 {
		before := checkasm.Filled(r.Uint64)
		got := checkasm.Call(checkasm.Entry("fastp.zeroRegistersArm"), before)
		want := checkasm.State{Flags: 0x60000000, Masks: got.Masks}
		want.General[18], want.General[28], want.General[29] = got.Masks[0], got.Masks[1], got.Masks[2]
		if *got != want {
			t.Fatalf("zeroRegistersArm leaves %x", *got)
		}
		table, digits, z := make([]uint64, 9*4*8), new([4]uint16), make([]element521, 10)
		for i := range table {
			table[i] = r.Uint64()
		}
		for i := range digits {
			digits[i] = uint16(r.IntN(64))
		}
		scanThree(&z[5][0], &table[0], 9, 8, digits)
		got = checkasm.Call(checkasm.Entry("fastp.scanThree"), before,
			address(&z[0]), address(&table[0]), 9, 8, address(digits))
		if [5]element521(z) != [5]element521(z[5:]) || [3]uint64{got.General[18], got.General[28], got.General[29]} != [3]uint64(got.Masks[:]) {
			t.Fatal("scanThree: other words with other registers, or a change of R18, R28 or R29")
		}
	}
}

// In words384, the second config, a scan of four elements that begins three before the end, or has three digits, is refused.
func TestScanBounds(t *testing.T) {
	for _, use := range configs384[1:2] {
		f := use.newField(16)
		table := f.table(nil, vec{0, 4}, vec{4, 4}, order(3), true)
		if !panics(func() { f.scan(vec{13, 4}, vec{0, 4}, table, make([]uint16, 4)) }) ||
			!panics(func() { f.scan(vec{0, 4}, vec{13, 4}, table, make([]uint16, 4)) }) ||
			!panics(func() { f.scan(vec{0, 4}, vec{4, 4}, table, make([]uint16, 3)) }) {
			t.Error("a scan beyond the end is not refused")
		}
		f.scan(vec{12, 4}, vec{0, 4}, table, make([]uint16, 4))
		a := slices.Repeat(field384{{1}}, 17)
		cut := &words384{a[:16:16]}
		if panics(func() { cut.scan(vec{0, 4}, vec{13, 4}, table, make([]uint16, 4)) }); a[16][0] != 1 {
			t.Error("a write before the panic")
		}
		f.scan(vec{0, 4}, vec{12, 4}, table, make([]uint16, 4))
	}
}

var escaped any
