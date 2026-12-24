package fastp

import "math/bits"

// A division is the state of an inversion for vector code with IFMA (chapter 7). This
// file has its two units in Go, as references that leave the same words; _asm/inverse.go says how divide finds its steps.
type division struct {
	// f, g, d and e side by side, in two's complement: eleven limbs of 48 bits, each times 16, and one for the sign.
	x [12][lanes]uint64
	m [12][lanes]uint64 // the modulus, in the lanes of d and e
	// A matrix of 48 steps as (u, r, u, r) and (v, q, v, q), raised by 2^48 since IFMA knows no signs.
	matrix [2][lanes]uint64
	inv    uint64 // −1/m modulo 2^64
}

const laneF, laneG, laneD, laneE = 0, 1, 2, 3

func (s *division) setMatrix(t matrix) {
	u, v, q, r := uint64(t.u+1<<48), uint64(t.v+1<<48), uint64(t.q+1<<48), uint64(t.r+1<<48)
	s.matrix = [2][lanes]uint64{{u, r, u, r}, {v, q, v, q}}
}

func setLane(x *[12][lanes]uint64, lane int, w *words) {
	for i := range 11 {
		x[i][lane] = (w[48*i/64]>>(48*i%64) | w[48*i/64+1]<<1<<(63-48*i%64)) << 16 >> 12
	}
}

// threesNeeded is the least n with 71n ≥ 188b − 196, after which f = ±1 (Lean: periodThree_unit).
func (md *modulus) threesNeeded() int {
	b := 64*(md.size-1) + bits.Len64(md.m[md.size-1])
	return (188*b - 196 + 70) / 71
}

// useLanes prepares inverseInLanes, for useUnits.
func (md *modulus) useLanes() {
	var start words
	s := &division{inv: md.inv}
	setLane(&s.x, laneF, &md.m)
	setLane(&s.x, laneE, start.setLimbs(&md.start))
	setLane(&s.m, laneD, &md.m)
	setLane(&s.m, laneE, &md.m)
	s.setMatrix(matrix{u: 1 << 48, r: 1 << 48}) // the identity
	md.first, md.passes = s, (md.threesNeeded()+47)/48
	if md.passes+2 >= 32 { // see setLast
		panic("fastp: internal error: too many passes")
	}
}

// inverseInLanes is inverse, with f·start ≡ d·x and g·start ≡ e·x.
func (md *modulus) inverseInLanes(x *words, public bool) words {
	s, early := *md.first, 0
	if public {
		early = 1
	}
	setLane(&s.x, laneG, x)
	divide(&s, md.passes, early)
	update(&s, 0)
	s.setLast()
	update(&s, 1<<47)
	return md.end(&s)
}

// end returns d modulo m, for d in [0, 2m).
func (md *modulus) end(s *division) words {
	var room [2 * (9 + 16)]uint64 // zeros lie 16 words ahead of the loops over z and less, as in mul
	z, less := (*words)(room[:]), (*words)(room[25:])
	s.d(z)
	keep := -less.sub(z, &md.m) // as reduce
	for i := range z {
		less[i] ^= (less[i] ^ z[i]) & keep
	}
	return *less
}

// setLast prepares the last update. Before it f = ±1, or d = 0, and |d| ≤ (passes + 2)·m < 32m. So f·d/64 + j·m/2^48 with
// j in [2^47, 3·2^47) lies in (0, 2m).
func (s *division) setLast() { s.setMatrix(matrix{u: int64(1-s.x[0][laneF]>>4&2) << 42}) }

// d sets z, which is zero, to d, which must not be negative.
func (s *division) d(z *words) {
	for i := range 11 {
		z[48*i/64] |= s.x[i][laneD] >> 4 << (48 * i % 64)
		z[48*i/64+1] |= s.x[i][laneD] >> 5 >> (63 - 48*i%64)
	}
}

// updateGeneric sets f = (u·f + v·g)/2^48 and g = (q·f + r·g)/2^48, exact but in the last call, and d and e likewise, with
// the multiples j·m added that make them exact and have j in [least, least + 2^48).
func updateGeneric(s *division, least uint64) {
	x := s.x
	for l := range lanes {
		column := func(k int, j uint64) (lo, hi uint64) {
			lo0, hi0 := madd(s.matrix[0][l], x[k][l])
			lo1, hi1 := madd(s.matrix[1][l], x[k][l^1])
			lo2, hi2 := madd(j, s.m[k][l])
			return lo0 + lo1 + lo2, hi0 + hi1 + hi2
		}
		lo, _ := column(0, 0)
		j, _ := madd(lo, s.inv)
		j = (j>>4-least)&mask48 + least
		lo, hi := column(0, j)
		carry := lo >> 52
		for k := range 11 {
			lo, next := column(k+1, j)
			sum := lo + (hi+carry)<<4 - x[k][l] - x[k][l^1]
			s.x[k][l], carry, hi = sum&(1<<52-1), uint64(int64(sum)>>52), next
		}
		s.x[11][l] = uint64(int64(s.x[10][l]<<12)>>63) << 4
	}
}

// divideGeneric wants the identity matrix in s. A pass updates by the matrix of s, and makes the matrix of the next 48
// steps by the rule of period three. If public is 1, it stops after a pass whose update leaves g = 0.
func divideGeneric(s *division, passes, public int) {
	var c int64
	for range passes {
		updateGeneric(s, 0)
		var t matrix
		t, c = threes(int64(s.x[0][laneF]>>4), int64(s.x[0][laneG]>>4), c, 48)
		s.setMatrix(t)
		var left uint64
		for _, limb := range s.x {
			left |= limb[laneG]
		}
		if public == 1 && left == 0 {
			break
		}
	}
}

// madd returns the low and the high 52 bits of the product of the low 52 bits of x and y.
func madd(x, y uint64) (lo, hi uint64) {
	hi, lo = bits.Mul64(x&(1<<52-1), y&(1<<52-1))
	return lo & (1<<52 - 1), hi<<12 | lo>>52
}

// threes returns the matrix of n steps by the rule of period three, and the counter after them.
func threes(f, g, c int64, n int) (matrix, int64) {
	t := matrix{1, 0, 0, 1}
	for i := range n {
		odd, plus := -(g & 1), int64(i%3/2*2-1) // g − f, g − f, g + f in turn
		swap := odd &^ (c >> 63)
		f, g = f^(f^g)&swap, (g+plus*f&odd)>>1
		t.u, t.q = 2*(t.u^(t.u^t.q)&swap), t.q+plus*t.u&odd
		t.v, t.r = 2*(t.v^(t.v^t.r)&swap), t.r+plus*t.v&odd
		c = -c&swap | (c+int64(min(i%3, 1)))&^swap
	}
	return t, c
}
