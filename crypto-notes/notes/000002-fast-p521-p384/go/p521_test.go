package fastp

import (
	"crypto/elliptic"
	"math/big"
	"math/rand/v2"
	"testing"
)

func (x *element521) big() *big.Int {
	z := new(big.Int)
	for i := 8; i >= 0; i-- {
		z.Lsh(z, 58).Add(z, new(big.Int).SetUint64(x[i]))
	}
	return z.Mod(z, elliptic.P521().Params().P)
}

// random521 returns an element of weight w, with limbs often at their ends.
func random521(r *rand.Rand, w uint64) (x element521) {
	for i := range x {
		top := w * (1<<58 + 1<<14) >> (i / 8)
		x[i] = [4]uint64{0, top, r.Uint64N(top), r.Uint64N(top)}[r.IntN(4)]
	}
	return x
}

func init() {
	implementations[1].extreme = func(f field, i int, r *rand.Rand) *big.Int {
		f.(field521)[i] = random521(r, 1)
		return f.(field521)[i].big()
	}
}

// TestElement521 runs the operations at the largest weight, and checks that they return weight 1.
func TestElement521(t *testing.T) {
	r := seeded(t)
	for range 20000 {
		a, b := random521(r, maxWeight), random521(r, maxWeight)
		var z [3]element521
		z[0].mul(&a, &b)
		z[1].sqr(&a)
		z[2].sub(&a, &b)
		x, y := a.big(), b.big()
		for i, want := range []*big.Int{new(big.Int).Mul(x, y), new(big.Int).Mul(x, x), new(big.Int).Sub(x, y)} {
			for j, limb := range z[i] {
				if limb > (1<<58+1<<14)>>(j/8) {
					t.Fatalf("operation %d on %x, %x: limb %d is %x", i, a, b, j, limb)
				}
			}
			if z[i].big().Cmp(want.Mod(want, elliptic.P521().Params().P)) != 0 {
				t.Fatalf("operation %d on %x, %x is wrong", i, a, b)
			}
		}
		if w := (field521{a}).get(0); w != wordsOf(x) {
			t.Fatalf("get(%x) = %x", a, w)
		}
	}
}
