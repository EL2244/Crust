package fastp

import (
	"math/big"
	"testing"
)

// The references invert, in the order of inverseInLanes, and the passes reach the counts proved in chapter 7.
func TestInverseInLanes(t *testing.T) {
	for _, m := range []*big.Int{p384().Params().P, p384().Params().N, p521().Params().P, p521().Params().N} {
		plain, md := newModulus(m, big.NewInt(3)), newModulus(m, big.NewInt(3))
		if md.useLanes(); md.threesNeeded() != map[int]int{384: 1015, 521: 1377}[m.BitLen()] || 48*md.passes < md.threesNeeded() || md.passes+2 >= 32 {
			t.Error(md.passes, " passes")
		}
		for i, x := range residues(t, m) {
			s, w := *md.first, wordsOf(x)
			setLane(&s.x, laneG, &w)
			divideGeneric(&s, md.passes, i%2)
			updateGeneric(&s, 0)
			s.setLast()
			updateGeneric(&s, 1<<47)
			if z := md.end(&s); z != plain.inverse(&w, false) {
				t.Fatalf("inverse(%x) = %x", x, z)
			}
		}
	}
}

// lane returns the number in lane l.
func (s *division) lane(l int) *big.Int {
	x := big.NewInt(int64(s.x[11][l]) >> 4)
	for k := 10; k >= 0; k-- {
		x.Lsh(x, 48).Add(x, new(big.Int).SetUint64(s.x[k][l]>>4))
	}
	return x
}

// divideGeneric follows the rule of period three on whole numbers, also where the counter grows large.
func TestRuleOfThree(t *testing.T) {
	md := *p521().n
	md.useLanes()
	for _, x := range residues(t, md.m.big()) {
		s, w := *md.first, wordsOf(x)
		setLane(&s.x, laneG, &w)
		divideGeneric(&s, 12, 0)
		updateGeneric(&s, 0)
		f, g, c := md.m.big(), new(big.Int).Set(x), 0
		for i := range 12 * 48 {
			next := new(big.Int).Set(g)
			if g.Bit(0) == 1 && i%3 == 2 {
				next.Add(g, f)
			} else if g.Bit(0) == 1 {
				next.Sub(g, f)
			}
			if g.Bit(0) == 1 && c >= 0 {
				f, c = g, -c
			} else if i%3 > 0 {
				c++
			}
			g = next.Rsh(next, 1)
		}
		if s.lane(laneF).Cmp(f) != 0 || s.lane(laneG).Cmp(g) != 0 {
			t.Fatalf("%x", x)
		}
	}
}

// inverseInLanes makes these calls, whatever the number of passes.
func TestOrderInLanes(t *testing.T) {
	md, r := *p521().n, seeded(t)
	needs(t, "ifma")
	md.useLanes()
	for _, x := range residues(t, md.m.big()) {
		s, w := *md.first, wordsOf(x)
		md.passes = 1 + r.IntN(30)
		setLane(&s.x, laneG, &w)
		divideGeneric(&s, md.passes, 0)
		updateGeneric(&s, 0)
		s.setLast()
		updateGeneric(&s, 1<<47)
		if md.end(&s) != md.inverseInLanes(&w, false) {
			t.Fatalf("%x, %d passes", x, md.passes)
		}
	}
}

func TestMadd(t *testing.T) {
	r := seeded(t)
	for range 100 {
		x, y := r.Uint64(), r.Uint64()
		want := new(big.Int).Mul(new(big.Int).SetUint64(x<<12>>12), new(big.Int).SetUint64(y<<12>>12))
		if lo, hi := madd(x, y); lo != want.Uint64()<<12>>12 || hi != want.Rsh(want, 52).Uint64() {
			t.Fatalf("%x, %x", x, y)
		}
	}
}

// The end of inverseInLanes takes all of its range, |d| < 32m.
func TestRangeInLanes(t *testing.T) {
	md := *p521().n
	needs(t, "ifma")
	md.useLanes()
	m, first := md.m.big(), md.first
	for turn := range 400 {
		f, z := int64(1-turn%2*2), new(big.Int).SetBytes(random(60))
		d := new(big.Int).Mul(m, big.NewInt([]int64{-31, 31}[turn/2%2]))
		d.Add(d, new(big.Int).Lsh(z, 6))
		for i := range first.x {
			limb := new(big.Int).Rsh(d, uint(48*i))
			first.x[i][laneF], first.x[i][laneD] = uint64(f>>min(i, 1))<<4, uint64(int64(d.Sign())>>1)<<4
			if i < 11 {
				first.x[i][laneF], first.x[i][laneD] = first.x[i][laneF]&(1<<52-1), limb.And(limb, big.NewInt(mask48)).Uint64()<<4
			}
		}
		if got := md.inverseInLanes(new(words), false); got != wordsOf(z.Mod(z.Mul(z, big.NewInt(f)), m)) {
			t.Fatalf("d = %x, f = %d: %x", d, f, got)
		}
	}
}
