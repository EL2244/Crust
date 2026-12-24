//go:build !purego

package fastp

import (
	"math/rand/v2"
	"testing"
	"unsafe"

	"fastp/internal/checkasm"
)

// needs skips a test of units that this processor does not run.
func needs(t *testing.T, config string) {
	t.Helper()
	if _, ok := configNamed(config); !ok {
		lacks(t, config, "no "+config)
	}
}

// The units of the inversion leave the same words as their references, whatever the registers hold.
func TestDivisionUnits(t *testing.T) {
	needs(t, "ifma")
	r := seeded(t)
	call := func(name string, s *division, args ...uintptr) { checked(t, name, unsafe.Pointer(s), args...) }
	for _, md := range []*modulus{p384().p, p384().n, p521().p, p521().n} {
		for i, x := range residues(t, md.m.big()) {
			got, w := new(division), wordsOf(x)
			*got = *md.first
			setLane(&got.x, laneG, &w)
			want, passes, public := *got, 1+r.IntN(md.passes+3), i%2
			call("divide", got, uintptr(passes), uintptr(public))
			if divideGeneric(&want, passes, public); *got != want {
				t.Fatalf("divide: %x, %d passes, public %d", x, passes, public)
			}
			// The largest entries, on d and e only, since f and g have to divide exactly.
			for _, least := range []uint64{0, 1 << 47} {
				call("update", got, uintptr(least))
				if updateGeneric(&want, least); *got != want {
					t.Fatalf("update: %x, least %x", x, least)
				}
				a := []int64{0, 1 << 48, r.Int64N(1 << 48)}[r.IntN(3)]
				sign := func() int64 { return 1 - 2*r.Int64N(2) }
				want.setMatrix(matrix{sign() * a, sign() * (1<<48 - a), sign() * (1<<48 - a), sign() * a})
				for k := range want.x {
					want.x[k][laneF], want.x[k][laneG] = 0, 0
				}
				*got = want
			}
		}
	}
}

var entries = map[string]uintptr{}

// checked calls a unit with random words in all registers.
func checked(t *testing.T, name string, s unsafe.Pointer, args ...uintptr) {
	if entries[name] == 0 {
		entries[name] = checkasm.Entry("fastp." + name)
	}
	before := checkasm.Filled(rand.Uint64)
	after := checkasm.Call(entries[name], before, append([]uintptr{address((*byte)(s))}, args...)...)
	if [2]uint64(after.General[r14:]) != [2]uint64(before.General[r14:]) || after.General[bp] != uint64(entries[name]) {
		t.Fatal(name, " changes BP, R14 or R15")
	}
	for _, v := range after.Vector[:16] {
		if [6]uint64(v[2:]) != [6]uint64{} {
			t.Fatal(name, " leaves upper halves")
		}
	}
}

func init() {
	if vectorLevel == 2 {
		callDivide30 = func(t *testing.T, s *division30, passes, public int) {
			checked(t, "divide30", unsafe.Pointer(s), uintptr(passes), uintptr(public))
		}
		callUpdate30 = func(t *testing.T, s *division30, least uint64) {
			checked(t, "update30", unsafe.Pointer(s), uintptr(least))
		}
	}
}
