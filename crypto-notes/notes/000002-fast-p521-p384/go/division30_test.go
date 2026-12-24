package fastp

import (
	"math/big"
	"testing"
)

// inverse30 agrees with inverse, and its units with their references. Without units the references take their place.
func TestInverse30(t *testing.T) {
	needs(t, "avx2")
	r := seeded(t)
	low := func(s division30) division30 {
		for i := range 2 * lanes {
			s.matrix[i/lanes][i%lanes] &= 1<<32 - 1
		}
		return s
	}
	for _, c := range []*curve{p384(), p521()} {
		for _, m := range []*modulus{c.p, c.n} {
			plain := newModulus(m.m.big(), new(words).setLimbs(&m.start).big())
			plain.start = m.start
			md := *plain
			if md.use30(); 24*md.passes < map[int]int{384: 1015, 521: 1377}[c.bits] || md.passes+3 >= 64 {
				t.Error(md.passes, " passes: too few for the bound, or too many for |d| < 64m")
			}
			for i, x := range residues(t, md.m.big()) {
				w := wordsOf(x)
				if a, b := md.inverse30(&w, false), md.inverse30(&w, true); a != plain.inverse(&w, false) || a != b {
					t.Fatalf("inverse(%x) = %x, %x", x, a, b)
				}
				got := new(division30)
				*got = *md.first30
				setLane30(&got.x, 1, &w)
				want, passes := *got, 1+r.IntN(md.passes+3)
				callDivide30(t, got, passes, i%2)
				if divide30Generic(&want, passes, i%2); low(*got) != low(want) {
					t.Fatalf("divide30: %x, %d passes, public %d", x, passes, i%2)
				}
				few, all := md, want // inverse30 makes these calls, whatever the number of passes
				update30Generic(&all, 0)
				if few.passes = passes; few.inverse30(&w, i%2 == 1) != md.end30(&all) {
					t.Fatalf("inverse30: %x, %d passes", x, passes)
				}
				for _, least := range []uint64{0, 1 << 29, r.Uint64N(3 << 30), 3 << 30} { // then the largest entries, on d and e, since f and g have to divide exactly
					callUpdate30(t, got, least)
					if update30Generic(&want, least); low(*got) != low(want) {
						t.Fatalf("update30: %x, least %x", x, least)
					}
					a := []int64{0, 1 << 24, r.Int64N(1 << 24)}[r.IntN(3)]
					sign := func() int64 { return 1 - 2*r.Int64N(2) }
					want.setMatrix(matrix{sign() * a, sign() * (1<<24 - a), sign() * (1<<24 - a), sign() * a})
					for k := range want.x {
						want.x[k][0], want.x[k][1] = 0, 0
					}
					*got = want
				}
			}
		}
	}
}

// The end of inverse30 takes all of its range, |d| < 64m.
func TestInverse30Range(t *testing.T) {
	needs(t, "avx2")
	for _, c := range []*curve{p384(), p521()} {
		m := c.n.m.big()
		for _, k := range []int64{-63, -62, -1, 0, 1, 62} {
			for _, f := range []int64{1, -1} {
				md := newModulus(m, big.NewInt(1))
				md.use30()
				s, d := *md.first30, new(big.Int).Mul(m, big.NewInt(k))
				d.Add(d, big.NewInt(128*5))
				for i := range s.x {
					limb := new(big.Int).Rsh(d, uint(30*i)).Int64()
					if s.x[i][laneF], s.x[i][laneD] = uint64(f>>min(i, 1)), uint64(limb); i < 18 {
						s.x[i][laneF], s.x[i][laneD] = s.x[i][laneF]&mask30, s.x[i][laneD]&mask30
					}
					s.x[i][laneG], s.x[i][laneE] = 0, 0
				}
				want := new(big.Int).Mod(big.NewInt(5*f), m)
				if got := md.end30(&s); got != wordsOf(want) {
					t.Errorf("%d bits, d = %d·m + 640, f = %d: %x", c.bits, k, f, got)
				}
			}
		}
	}
}

func configNamed(name string) (config, bool) {
	for _, c := range configs521 {
		if c.name == name {
			return c, true
		}
	}
	return config{}, false
}

// With AVX-512 these go through checkasm.
var callDivide30 = func(_ *testing.T, s *division30, passes, public int) { divide30(s, passes, public) }
var callUpdate30 = func(_ *testing.T, s *division30, least uint64) { update30(s, least) }
