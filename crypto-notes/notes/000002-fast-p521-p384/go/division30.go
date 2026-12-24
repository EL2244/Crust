package fastp

// A division30 is the state of an inversion for AVX2, which multiplies the low 32 bits of two words (chapter 7).
// This file has references for its two units: they leave the same limbs and the same low halves of the matrix.
type division30 struct {
	below  [lanes]uint64     // takes the limb that an update clears
	x      [19][lanes]uint64 // f, g, d and e side by side, in limbs of 30 bits; the last has the sign
	m      [19][lanes]uint64 // the modulus, in the lanes of d and e
	matrix [2][lanes]uint64  // of 24 steps, times 64, as (u, r, u, r) and (v, q, v, q) in the low halves
	inv    [1][lanes]uint64  // −1/m modulo 2^64, in the lanes of d and e
}

const mask30 = 1<<30 - 1

func (s *division30) setMatrix(t matrix) {
	u, v, q, r := uint64(t.u<<6), uint64(t.v<<6), uint64(t.q<<6), uint64(t.r<<6)
	s.matrix = [2][lanes]uint64{{u, r, u, r}, {v, q, v, q}}
}

func setLane30(x *[19][lanes]uint64, lane int, w *words) {
	for i := range 18 {
		x[i][lane] = (w[30*i/64]>>(30*i%64) | w[30*i/64+1]<<1<<(63-30*i%64)) & mask30
	}
}

// use30 prepares inverse30, for useUnits. start has a factor of 64 and the end divides by 128, so e starts doubled.
func (md *modulus) use30() {
	var start words
	start.setLimbs(&md.start)
	start.add(&start, &start)
	s := &division30{inv: [1][lanes]uint64{{laneD: md.inv, laneE: md.inv}}}
	setLane30(&s.x, laneF, &md.m)
	setLane30(&s.x, laneE, &start)
	setLane30(&s.m, laneD, &md.m)
	setLane30(&s.m, laneE, &md.m)
	s.setMatrix(matrix{u: 1 << 24, r: 1 << 24}) // changes nothing
	md.first30, md.passes = s, (md.threesNeeded()+23)/24
}

// inverse30 is inverse, with f·2·start ≡ d·x and g·2·start ≡ e·x.
func (md *modulus) inverse30(x *words, public bool) words {
	s, early := *md.first30, 0
	if public {
		early = 1
	}
	setLane30(&s.x, laneG, x)
	divide30(&s, md.passes, early)
	update30(&s, 0)
	return md.end30(&s)
}

// end30 returns f·d/128 modulo m.
func (md *modulus) end30(s *division30) (z words) {
	// f = ±1, or d = 0, and |d| ≤ (passes + 3)·m < 64m. So (f·d + j·m/2^23)/128 with j in [2^29, 3·2^29) lies in (0, 2m).
	// The matrix f·2^17 is held times 2^6, and the update divides by 2^30.
	s.setMatrix(matrix{u: int64(1-s.x[0][laneF]&2) << 17})
	update30(s, 1<<29)
	for i := range 18 {
		z[30*i/64] |= s.x[i][laneD] << (30 * i % 64)
		z[30*i/64+1] |= s.x[i][laneD] >> 1 >> (63 - 30*i%64)
	}
	return md.reduce(&z)
}

// update30Generic sets f = (u·f + v·g)/2^30 and g = (q·f + r·g)/2^30 for the matrix as it is held, exact but in the last
// call, and d and e likewise, with the multiples j·m added that make them exact and have j in [least, least + 2^30).
func update30Generic(s *division30, least uint64) {
	x := s.x
	for l := range lanes {
		column := func(k int) int64 {
			return int64(int32(s.matrix[0][l]))*int64(int32(x[k][l])) + int64(int32(s.matrix[1][l]))*int64(int32(x[k][l^1]))
		}
		j := (uint64(column(0))*s.inv[0][l]-least)&mask30 + least
		carry := (column(0) + int64(j*s.m[0][l])) >> 30
		for k := range 18 {
			carry += column(k+1) + int64(j*s.m[k+1][l])
			s.x[k][l], carry = uint64(carry&mask30), carry>>30
		}
		s.x[18][l] = uint64(carry)
	}
}

// divide30Generic is like divideGeneric, with 24 steps a pass, and like it wants the matrix that changes nothing in s.
func divide30Generic(s *division30, passes, public int) {
	var c int64
	for range passes {
		update30Generic(s, 0)
		var t matrix
		t, c = threes(int64(s.x[0][laneF]), int64(s.x[0][laneG]), c, 24)
		s.setMatrix(t)
		var g uint64
		for _, limb := range s.x {
			g |= limb[laneG]
		}
		if public == 1 && g == 0 {
			break
		}
	}
}
