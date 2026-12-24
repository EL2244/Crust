//go:build !amd64 || purego

package fastp

import (
	"math/big"
	"testing"
)

func needs(*testing.T, string) {} // the references run anywhere

// Where the units for amd64 are absent, their callers run on the references.
func TestDivisionCallers(t *testing.T) {
	for _, m := range []*big.Int{p384().Params().P, p521().Params().N} {
		plain, lanes, thirty := newModulus(m, big.NewInt(3)), newModulus(m, big.NewInt(3)), newModulus(m, big.NewInt(3))
		lanes.useLanes()
		thirty.use30()
		for i, x := range residues(t, m) {
			w := wordsOf(x)
			if want := plain.inverseGeneric(&w, false); lanes.inverseInLanes(&w, i%2 == 0) != want || thirty.inverse30(&w, i%2 == 0) != want {
				t.Fatalf("%x", x)
			}
		}
	}
}
