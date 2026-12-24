package fastp

import (
	"crypto/rand"
	"math/big"
	"os"
	"strings"
	"testing"
	"time"
)

func (w words) big() *big.Int {
	var b [72]byte
	w.fillBytes(b[:])
	return new(big.Int).SetBytes(b[:])
}

// residues returns numbers below m: random ones, ones near powers of two and near m, and slow inputs of the inversion.
func residues(t *testing.T, m *big.Int) (xs []*big.Int) {
	for i := range uint(m.BitLen()) {
		x, _ := rand.Int(rand.Reader, m)
		p := new(big.Int).Lsh(big.NewInt(1), i)
		xs = append(xs, x, p, new(big.Int).Sub(m, p), new(big.Int).Sub(p, big.NewInt(1)))
	}
	slow, err := os.ReadFile("testdata/slow.txt")
	if err != nil {
		t.Fatal(err)
	}
	for _, line := range strings.Split(string(slow), "\n") {
		if x, ok := new(big.Int).SetString(line, 16); ok && x.Cmp(m) < 0 {
			xs = append(xs, x)
		}
	}
	return xs
}

func TestModulus(t *testing.T) {
	for _, c := range subjects() {
		for md, scale := range map[*modulus]*big.Int{c.p: big.NewInt(1), c.n: c.half.big()} {
			m := md.m.big()
			r := new(big.Int).Lsh(big.NewInt(1), uint(64*md.size))
			r.ModInverse(r, m)
			xs := residues(t, m)
			for i, x := range xs {
				w, want := wordsOf(x), new(big.Int)
				if want.ModInverse(x, m) != nil {
					want.Mul(want, scale).Mod(want, m)
				}
				if a, b := md.inverse(&w, false), md.inverse(&w, true); a.big().Cmp(want) != 0 || a != b {
					t.Fatalf("inverse(%x) = %x, %x", x, a, b)
				}
				for _, y := range []*big.Int{x, xs[(i+1)%len(xs)], xs[i*i%len(xs)], xs[2]} {
					v := wordsOf(y)
					if got := md.mul(&w, &v); got.big().Cmp(want.Mul(x, y).Mul(want, r).Mod(want, m)) != 0 {
						t.Fatalf("mul(%x, %x) = %x", x, y, got)
					}
				}
				var over words
				over.add(&w, &md.m)
				if md.reduce(&w) != w || md.reduce(&over) != w || md.inRange(&over) != 0 || md.inRange(&w) != uint64(x.Sign()) {
					t.Fatalf("reduce or inRange of %x", x)
				}
				var l limbs
				if l.setWords(&w); *over.setLimbs(&l) != w {
					t.Fatalf("limbs of %x", x)
				}
			}
		}
	}
}

// divsteps is thirty steps of the rule of chapter 7 on −f, and the passes reach the counts proved there, which no known
// input needs.
func TestDivsteps(t *testing.T) {
	if 60*p384().n.passes < 883 || 60*p521().p.passes < 1199 {
		t.Error("too few passes")
	}
	r := seeded(t)
	for range 100000 {
		f0, g0, c := r.Int64N(1<<30)|1, r.Int64N(1<<30), r.Int64N(80)-40
		got, counter := divsteps(f0, g0, -1-c)
		f, g, want := -f0, g0, matrix{1, 0, 0, 1}
		for range 30 {
			u, v, q, r := want.u, want.v, want.q, want.r
			switch {
			case g&1 == 0:
				c, g, want = c+1, g/2, matrix{2 * u, 2 * v, q, r}
			case c < 0:
				c, g, want = c+1, (g+f)/2, matrix{2 * u, 2 * v, q - u, r - v}
			default:
				c, f, g, want = -c, g, (g-f)/2, matrix{-2 * q, -2 * r, q + u, r + v}
			}
		}
		if got != want || counter != -1-c {
			t.Fatal(f0, g0, got, want)
		}
	}
}

// The inversions of secrets do not stop early: with a thousand times the passes, which change no result, they take long.
func TestSecretInversionsRunOut(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		other, k, _ := c.keys()
		dh, _ := other.PublicKey.ECDH()
		peer := c.newPeer(dh, c.secret)
		for md, calls := range map[*modulus][]func(){
			c.n: {func() { _, _ = k.SignRaw(random(48)) }},
			c.p: {func() { _, _ = k.SignRaw(random(48)) }, func() { _, _ = k.ECDHWith(peer) }, func() { k.makePoint() }},
		} {
			for i, call := range calls {
				usual := least(20, call)
				md.passes *= 1000
				if long := least(3, call); long < 8*usual {
					t.Errorf("call %d modulo %x took %v, and %v with more passes", i, md.m, usual, long)
				}
				md.passes /= 1000
			}
		}
	})
}

// least returns the shortest time of n calls, which a busy machine moves least.
func least(n int, call func()) time.Duration {
	d := time.Hour
	for range n {
		start := time.Now()
		call()
		d = min(d, time.Since(start))
	}
	return d
}
