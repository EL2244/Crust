//go:build !purego

package fastp

import (
	"testing"

	"fastp/internal/checkasm"
)

// The unit gives what the reference gives, for secret and public numbers.
func TestDivide(t *testing.T) {
	for _, c := range []*curve{p384(), p521()} {
		for _, md := range []*modulus{c.p, c.n} {
			for _, x := range residues(t, md.m.big()) {
				w := wordsOf(x)
				for _, public := range []bool{false, true} {
					if got, want := md.inverseByUnits(&w, public), md.inverseGeneric(&w, public); got != want {
						t.Fatalf("1/%x: %x, want %x", x, got, want)
					}
				}
			}
		}
	}
}

// The first update only carries: it adds no multiple of the modulus, and puts zeros below.
func TestDivideCarries(t *testing.T) {
	r := seeded(t)
	for range 20 {
		var l lanes30
		var m [19]uint32
		for i := range l {
			l[i] = [2]uint64{r.Uint64()&(mask30<<32|mask30) ^ veil, r.Uint64()&(mask30<<32|mask30) ^ veil}
			m[i] = r.Uint32() & mask30
		}
		l[0] = [2]uint64{veil, veil}
		want := l
		if divideNEON(&l, &m, r.Uint64()|1, 1, false); l != want {
			t.Fatalf("%x, want %x", l, want)
		}
	}
}

// divideNEON takes all from its arguments, writes to l alone, and keeps R18, R28 and R29.
func TestDivideABI(t *testing.T) {
	r := seeded(t)
	for range 20 {
		in := new(struct {
			before [4]uint32
			l      lanes30
			m      [19]uint32
		})
		for i := range in.l {
			in.l[i] = [2]uint64{r.Uint64(), r.Uint64()}
			in.m[i] = r.Uint32()
		}
		in.l[1][0] &^= 1 // f is odd
		want, m, inv := *in, in.m, r.Uint64()
		divideNEON(&want.l, &want.m, inv, 3, false)
		got := checkasm.Call(checkasm.Entry("fastp.divideNEON"), checkasm.Filled(r.Uint64),
			address(&in.l), address(&in.m), uintptr(inv), 3, 0)
		if *in != want || in.m != m || in.before != [4]uint32{} || [3]uint64{got.General[18], got.General[28], got.General[29]} != [3]uint64(got.Masks[:]) {
			t.Fatal("other words with other registers, a write outside l, or a change of R18, R28 or R29")
		}
		escaped = in
	}
}
