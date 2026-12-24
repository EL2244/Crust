package main

import (
	"crypto/sha3"
)

const (
	DSA_K     = 6
	DSA_L     = 5
	DSA_TAU   = 49
	DSA_G1    = 1 << 19
	DSA_G2    = (8380417 - 1) / 32
	DSA_BETA  = 196
	DSA_OMEGA = 55
	DSA_D     = 13
)

type Poly [256]uint64 // coefficients mod q in [0,q)

var zetas [256]uint64

func brv8(x int) int {
	r := 0
	for i := 0; i < 8; i++ {
		r = (r << 1) | ((x >> i) & 1)
	}
	return r
}

func init() {
	for k := 0; k < 256; k++ {
		zetas[k] = powQ(1753, uint64(brv8(k)))
	}
}

func NTTq(w Poly) Poly {
	k := 0
	for ln := 128; ln >= 1; ln >>= 1 {
		for st := 0; st < 256; st += 2 * ln {
			k++
			z := zetas[k]
			for j := st; j < st+ln; j++ {
				t := z * w[j+ln] % Q
				w[j+ln] = subQ(w[j], t)
				w[j] = addQ(w[j], t)
			}
		}
	}
	return w
}
func INTTq(w Poly) Poly {
	k := 256
	for ln := 1; ln < 256; ln <<= 1 {
		for st := 0; st < 256; st += 2 * ln {
			k--
			z := Q - zetas[k]
			for j := st; j < st+ln; j++ {
				t := w[j]
				w[j] = addQ(t, w[j+ln])
				w[j+ln] = z * subQ(t, w[j+ln]) % Q
			}
		}
	}
	f := uint64(8347681) // 256^-1 mod q
	for j := range w {
		w[j] = w[j] * f % Q
	}
	return w
}
func pmulNTT(a, b Poly) Poly {
	var c Poly
	for i := range c {
		c[i] = a[i] * b[i] % Q
	}
	return c
}
func padd(a, b Poly) Poly {
	var c Poly
	for i := range c {
		c[i] = addQ(a[i], b[i])
	}
	return c
}
func psub(a, b Poly) Poly {
	var c Poly
	for i := range c {
		c[i] = subQ(a[i], b[i])
	}
	return c
}

// ExpandA in the NTT domain, [r][s]
func ExpandA(rho []byte) [DSA_K][DSA_L]Poly {
	var A [DSA_K][DSA_L]Poly
	for r := 0; r < DSA_K; r++ {
		for s := 0; s < DSA_L; s++ {
			h := sha3.NewSHAKE128()
			h.Write(rho)
			h.Write([]byte{byte(s), byte(r)})
			j := 0
			var b [3]byte
			for j < 256 {
				h.Read(b[:])
				z := uint64(b[0]) | uint64(b[1])<<8 | uint64(b[2]&127)<<16
				if z < Q {
					A[r][s][j] = z
					j++
				}
			}
		}
	}
	return A
}

// SampleInBall reads the first 256 bytes of its stream, as specs/moulin-majority.md says.
func SampleInBall(ct []byte) Poly {
	var c Poly
	buf := sha3.SumSHAKE256(ct, 256)
	h := uint64(0)
	for i := 0; i < 8; i++ {
		h |= uint64(buf[i]) << (8 * i)
	}
	pos := 8
	for i := 256 - DSA_TAU; i < 256; i++ {
		j := 256
		for pos < 256 {
			jj := int(buf[pos])
			pos++
			if jj <= i {
				j = jj
				break
			}
		}
		if j == 256 {
			break
		}
		c[i] = c[j]
		if (h>>uint(i+DSA_TAU-256))&1 == 1 {
			c[j] = Q - 1
		} else {
			c[j] = 1
		}
	}
	return c
}

func Power2Round(r uint64) (uint64, int64) {
	r0 := int64(r) % (1 << DSA_D)
	if r0 > 1<<(DSA_D-1) {
		r0 -= 1 << DSA_D
	}
	return uint64((int64(r) - r0) >> DSA_D), r0
}

func Decompose(r uint64) (uint64, int64) {
	rp := int64(r % Q)
	r0 := rp % (2 * DSA_G2)
	if r0 > DSA_G2 {
		r0 -= 2 * DSA_G2
	}
	if rp-r0 == int64(Q)-1 {
		return 0, r0 - 1
	}
	return uint64((rp - r0) / (2 * DSA_G2)), r0
}
func HighBits(r uint64) uint64 { h, _ := Decompose(r); return h }

func UseHint(h int, r uint64) uint64 {
	m := int64(16)
	r1, r0 := Decompose(r)
	if h == 1 && r0 > 0 {
		return uint64((int64(r1) + 1) % m)
	}
	if h == 1 && r0 <= 0 {
		return uint64(((int64(r1)-1)%m + m) % m)
	}
	return r1
}

func simpleBitPack(w []uint64, b uint) []byte { return packVec(w, b) }

func pkEncode(rho []byte, t1 [DSA_K]Poly) []byte {
	out := append([]byte{}, rho...)
	for i := 0; i < DSA_K; i++ {
		out = append(out, packVec(t1[i][:], 10)...)
	}
	return out
}
func w1Encode(w1 [DSA_K]Poly) []byte {
	var out []byte
	for i := 0; i < DSA_K; i++ {
		out = append(out, packVec(w1[i][:], 4)...)
	}
	return out
}

// z as centred ints
func sigEncode(ct []byte, z [DSA_L][256]int64, h [DSA_K][256]int) []byte {
	out := append([]byte{}, ct...)
	for i := 0; i < DSA_L; i++ {
		v := make([]uint64, 256)
		for j := 0; j < 256; j++ {
			v[j] = uint64(int64(DSA_G1) - z[i][j])
		}
		out = append(out, packVec(v, 20)...)
	}
	y := make([]byte, DSA_OMEGA+DSA_K)
	idx := 0
	for i := 0; i < DSA_K; i++ {
		for j := 0; j < 256; j++ {
			if h[i][j] != 0 {
				y[idx] = byte(j)
				idx++
			}
		}
		y[DSA_OMEGA+i] = byte(idx)
	}
	return append(out, y...)
}

func shakeN(n int, parts ...[]byte) []byte {
	h := sha3.NewSHAKE256()
	for _, p := range parts {
		h.Write(p)
	}
	return readN(h, n)
}

func t1Decode(pk []byte) [DSA_K]Poly {
	var t1 [DSA_K]Poly
	for i := 0; i < DSA_K; i++ {
		b := pk[32+320*i : 32+320*(i+1)]
		var acc uint64
		var nacc uint
		pos := 0
		for j := 0; j < 256; j++ {
			for nacc < 10 {
				acc |= uint64(b[pos]) << nacc
				pos++
				nacc += 8
			}
			t1[i][j] = acc & 1023
			acc >>= 10
			nacc -= 10
		}
	}
	return t1
}

func VerifyInternal(pk, M, sig []byte) bool {
	if len(sig) != 48+5*640+DSA_OMEGA+DSA_K {
		return false
	}
	rho := pk[:32]
	t1 := t1Decode(pk)
	ct := sig[:48]
	var z [DSA_L]Poly
	for i := 0; i < DSA_L; i++ {
		b := sig[48+640*i : 48+640*(i+1)]
		var acc uint64
		var nacc uint
		pos := 0
		for j := 0; j < 256; j++ {
			for nacc < 20 {
				acc |= uint64(b[pos]) << nacc
				pos++
				nacc += 8
			}
			v := int64(acc & (1<<20 - 1))
			acc >>= 20
			nacc -= 20
			zz := int64(DSA_G1) - v
			if zz >= DSA_G1-DSA_BETA || zz <= -(DSA_G1-DSA_BETA) {
				return false
			}
			z[i][j] = modQ(zz)
		}
	}
	y := sig[48+5*640:]
	var h [DSA_K][256]int
	idx := 0
	for i := 0; i < DSA_K; i++ {
		e := int(y[DSA_OMEGA+i])
		if e < idx || e > DSA_OMEGA {
			return false
		}
		first := idx
		for idx < e {
			if idx > first && y[idx-1] >= y[idx] {
				return false
			}
			h[i][y[idx]] = 1
			idx++
		}
	}
	for i := idx; i < DSA_OMEGA; i++ {
		if y[i] != 0 {
			return false
		}
	}
	A := ExpandA(rho)
	tr := shakeN(64, pk)
	mu := shakeN(64, tr, M)
	c := SampleInBall(ct)
	ch := NTTq(c)
	var zh [DSA_L]Poly
	for i := range z {
		zh[i] = NTTq(z[i])
	}
	var w1 [DSA_K]Poly
	for r := 0; r < DSA_K; r++ {
		var acc Poly
		for s := 0; s < DSA_L; s++ {
			acc = padd(acc, pmulNTT(A[r][s], zh[s]))
		}
		var t Poly
		for j := 0; j < 256; j++ {
			t[j] = t1[r][j] << DSA_D % Q
		}
		acc = psub(acc, pmulNTT(ch, NTTq(t)))
		w := INTTq(acc)
		for j := 0; j < 256; j++ {
			w1[r][j] = UseHint(h[r][j], w[j])
		}
	}
	ct2 := shakeN(48, mu, w1Encode(w1))
	for i := range ct {
		if ct[i] != ct2[i] {
			return false
		}
	}
	return true
}
