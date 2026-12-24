package main

import (
	"fmt"
	"math/big"
	"math/rand"
	"testing"
)

// inverting stands at the first group of INVERT, on a modulo q with the slots of fastp_new_modulus for the scale 1. The
// sign of −q lies in the last of 7 or 9 limbs, with zeros above.
func inverting(text string, public bool, passes int64, a, q *big.Int) *runner {
	count := 9 - 2*oneIf(q.BitLen() <= 384)
	m := start(text, "neon521", 0, 0, order{"INVERT", count + 16*oneIf(public), memoryAt + 8*passes<<11, memoryAt + int64(work), memoryAt})
	may := m.writes
	m.writes = func(at int64) bool { return may(at) || at-memoryAt-int64(work) < 72 && at-memoryAt >= int64(work) }
	for i := range 9 {
		m.write(memoryAt+int64(work+8*i), large(a).bits(64*i, 64*i+64), 8)
		for k, x := range []*big.Int{q, new(big.Int).Neg(q), power(6)} {
			limb := zero
			if i < count {
				limb = large(x).bits(60*i, []int{60*i + 60, noEnd}[oneIf(i == count-1)])
			}
			m.write(memoryAt+int64((k+1)*slot+8*i), limb, 8)
		}
	}
	m.write(memoryAt+72, zero.sub(large(new(big.Int).ModInverse(q, power(64)))), 8)
	m.loses = true // the steps choose by secrets
	m.run("LINVERT_group")
	return m
}

// largest has the largest modulus, and the most passes for which the end holds.
func largest(text string) *runner { return inverting(text, false, 27, new(big.Int), below(521).hi) }

// reduces runs to the last reduction and returns the number there.
func (m *runner) reduces() *form {
	m.run("Lreduce")
	x := zero
	for i, r := range xs(5, 9) {
		x = x.add(m.get(r).bits(0, 64).shl(64 * i))
	}
	return x
}

// inverse runs INVERT on numbers of both sizes. It has the groups that the rule needs and one more, and stops early if and
// only if a is public.
func inverse(text string) {
	for _, c := range [][3]int64{{328, 223, 20}, {242, 165, 15}} {
		q := new(big.Int).Exp(big.NewInt(3), big.NewInt(c[0]), nil)
		a := new(big.Int).Exp(big.NewInt(5), big.NewInt(c[1]), nil)
		for _, public := range []bool{false, true} {
			m := inverting(text, public, c[2], a, q)
			congruent(power(600), m.limbs(3, nil), small(2<<6))
			if fixedValue(m.get("x25")) != map[int64]int64{20: 46, 15: 34}[c[2]]+1 { // of 30 steps, for 1,377 and 1,014
				panic("another number of groups")
			}
			if m.run("LINVERT_last"); (fixedValue(m.get("x25")) > 0) != public {
				panic("another end")
			}
			congruent(q, m.reduces().mul(large(a)), small(1))
		}
	}
}

// limbs puts x into column c of f, g, d, e, or reads it if x is nil.
func (m *runner) limbs(c int, x func(i int) *form) *form {
	sum := zero
	for i := range invertLimbs {
		at := fmt.Sprintf("v%d.s[%d]", firstLimbA64+i, c)
		if x != nil {
			m.set(at, octets(x(i), 4))
		}
		sum = sum.add(m.get(at).signed(32).shl(30 * i))
	}
	return sum
}

// limbsOf cuts x into limbs of 30 bits and a last one with the sign.
func limbsOf(x *form) func(i int) *form {
	return func(i int) *form { return x.bits(30*i, []int{30*i + 30, noEnd}[i/17]) }
}

// rangeOfD bounds |d| and |e|. e starts below 2m, the first update leaves it, and each other adds m at most, since
// |u| + |v| ≤ 2^30 and j < 2^30.
func rangeOfD(m *runner) extent {
	groups := fixedValue(m.get("x25"))
	most := new(big.Int).Mul(below(521).hi, big.NewInt(2+groups-1))
	return extent{new(big.Int).Neg(most), most}
}

// update follows a group on any limbs and any matrix: 2^30 times the new values are the sums, less their low limbs.
func update(text string) {
	m := largest(text)
	var old, matrix [4]*form
	for c := range old {
		old[c] = m.limbs(c, func(i int) *form {
			if i == 17 {
				return anyIn(rangeOfD(m).down(510))
			}
			return anyIn(below(30 + c/3))
		})
		matrix[c] = anyIn(between(-1<<30, 1<<30))
		m.set(xs(5, 4)[c], octets(matrix[c], 8))
	}
	m.run("LINVERT_group")
	for c := range old {
		sum := matrix[c%2*2].mul(old[c&2]).add(matrix[c%2*2+1].mul(old[c&2+1]))
		if c >= 2 {
			j := m.get([]string{"v28.s[0]", "v28.s[1]"}[c%2])
			j.within(below(30))
			sum = sum.add(j.mul(large(below(521).hi)))
		}
		sum.sub(m.limbs(c, nil).shl(30)).within(below(30))
	}
}

// lastUpdate follows the end for f = ±1: the number that is reduced is ⌊(f·2^23·d + j·m)/2^30⌋, and lies in [0, 2m).
// That j makes divisions exact is left to inverse.
func lastUpdate(text string) {
	for _, f := range []int64{-1, 1} {
		m := largest(text)
		m.limbs(0, limbsOf(small(f)))
		d := m.limbs(2, limbsOf(anyIn(rangeOfD(m))))
		m.pc = m.label("LINVERT_last")
		x := m.reduces()
		x.within(extent{new(big.Int), below(522).hi}.plus(between(0, -2)))
		d.mul(small(f << 23)).add(m.get("v28.s[0]").mul(large(below(521).hi))).sub(x.shl(30)).within(below(30))
	}
}

// packed compares two groups of steps on x and y, which carry a column of the matrix above f and g, with plain steps.
func packed(text string, f, g, c int64) {
	m := largest(text)
	m.limbs(0, limbsOf(small(f)))
	m.limbs(1, limbsOf(small(g)))
	m.set("x13", octets(small(f&(1<<30-1)), 8))
	m.set("x14", octets(small(g&(1<<30-1)<<2), 8))
	m.set("x26", octets(small(-c), 8))
	for range 2 {
		m.run("LINVERT_group")
		u, v, q, r := int64(1), int64(0), int64(0), int64(1)
		for i := range 30 {
			s, more := []int64{-1, -1, 1}[i%3], []int64{0, 1, 1}[i%3]
			switch {
			case g&1 == 0:
				g, c, u, v = g/2, c+more, 2*u, 2*v
			case c >= 0:
				f, g, c, u, v, q, r = g, (g+s*f)/2, -c, 2*q, 2*r, q+s*u, r+s*v
			default:
				g, c, u, v, q, r = (g+s*f)/2, c+more, 2*u, 2*v, q+s*u, r+s*v
			}
		}
		for name, want := range map[string]int64{"w5": u, "w6": v, "w7": q, "w8": r, "w26": -c} {
			if int32(fixedValue(m.get(name).bits(0, 32))) != int32(want) {
				panic("another matrix")
			}
		}
	}
}

func packedSteps(text string) {
	const ones = 1<<30 - 1
	for _, t := range []int64{-40, -1, 0, 15} {
		for _, fg := range [][2]int64{{1, 0}, {ones, 0}, {1, ones}, {ones, 1}, {1, 1}, {ones, ones},
			{1, ones - 1}, {ones, ones - 1}, {1, 1 << 29}} {
			packed(text, fg[0], fg[1], t)
		}
	}
	random := rand.New(rand.NewSource(1))
	for range 30 {
		packed(text, int64(random.Uint64())>>3|1, int64(random.Uint64())>>3, random.Int63n(21)-10)
	}
}

func TestInvertA64(t *testing.T) {
	text := written()
	update(text)
	lastUpdate(text)
	packedSteps(text)
	inverse(text)
}
