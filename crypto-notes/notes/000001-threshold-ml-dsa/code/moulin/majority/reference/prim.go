package main

import (
	"crypto/sha3"
	"encoding/binary"
	"math/big"
	"math/bits"
)

const P uint64 = 16476570255361
const Q uint64 = 8380417

// ---------- SP 800-185 encodings ----------
func leftEncode(x uint64) []byte {
	n := 1
	for v := x >> 8; v > 0; v >>= 8 {
		n++
	}
	b := make([]byte, n+1)
	b[0] = byte(n)
	for i := 0; i < n; i++ {
		b[n-i] = byte(x >> (8 * i))
	}
	return b
}
func rightEncode(x uint64) []byte {
	n := 1
	for v := x >> 8; v > 0; v >>= 8 {
		n++
	}
	b := make([]byte, n+1)
	for i := 0; i < n; i++ {
		b[n-1-i] = byte(x >> (8 * i))
	}
	b[n] = byte(n)
	return b
}
func encodeString(s []byte) []byte {
	return append(leftEncode(uint64(len(s))*8), s...)
}
func enc(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, encodeString(p)...)
	}
	return out
}
func bytepad(x []byte, w int) []byte {
	out := append(leftEncode(uint64(w)), x...)
	for len(out)%w != 0 {
		out = append(out, 0)
	}
	return out
}
func lab(name string) []byte { return []byte("moulin-m/1/" + name) }

func Hash(l string, parts ...[]byte) []byte {
	h := sha3.New512()
	h.Write(enc(append([][]byte{lab(l)}, parts...)...))
	return h.Sum(nil)
}
func XOF(l string, parts ...[]byte) *sha3.SHAKE {
	s := sha3.NewCSHAKE256(nil, lab(l))
	s.Write(enc(parts...))
	return s
}
func PRF(k []byte, l string, parts ...[]byte) *sha3.SHAKE {
	s := sha3.NewCSHAKE256([]byte("KMAC"), lab(l))
	s.Write(bytepad(encodeString(k), 136))
	s.Write(enc(parts...))
	s.Write(rightEncode(0))
	return s
}
func readN(s *sha3.SHAKE, n int) []byte {
	b := make([]byte, n)
	s.Read(b)
	return b
}
func u8(x int) []byte  { return []byte{byte(x)} }
func u16(x int) []byte { b := make([]byte, 2); binary.LittleEndian.PutUint16(b, uint16(x)); return b }
func u32(x int) []byte { b := make([]byte, 4); binary.LittleEndian.PutUint32(b, uint32(x)); return b }
func u64(x uint64) []byte {
	b := make([]byte, 8)
	binary.LittleEndian.PutUint64(b, x)
	return b
}

// Draw n values modulo m from a stream.
func Draw(s *sha3.SHAKE, m uint64, n int) []uint64 {
	nb, bitsN := 6, uint(44)
	if m == Q {
		nb, bitsN = 3, 23
	}
	out := make([]uint64, 0, n)
	limit := n * 2
	if limit < 1<<22 {
		limit = 1 << 22
	}
	limit += 1024
	buf := make([]byte, nb*4096)
	pos := len(buf)
	for c := 0; c < limit && len(out) < n; c++ {
		if pos >= len(buf) {
			s.Read(buf)
			pos = 0
		}
		var v uint64
		for i := 0; i < nb; i++ {
			v |= uint64(buf[pos+i]) << (8 * i)
		}
		pos += nb
		v &= (1 << bitsN) - 1
		if v < m {
			out = append(out, v)
		}
	}
	for len(out) < n {
		out = append(out, 0)
	}
	return out
}

// Draw reads its stream ahead in blocks, which is sound because no stream is read again after a Draw.

// ---------- field arithmetic ----------
func mulP(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, r := bits.Div64(hi, lo, P)
	return r
}
func addP(a, b uint64) uint64 {
	c := a + b
	if c >= P {
		c -= P
	}
	return c
}
func subP(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + P - b
}
func negP(a uint64) uint64 {
	if a == 0 {
		return 0
	}
	return P - a
}
func powP(a, e uint64) uint64 {
	r := uint64(1)
	for e > 0 {
		if e&1 == 1 {
			r = mulP(r, a)
		}
		a = mulP(a, a)
		e >>= 1
	}
	return r
}
func invP(a uint64) uint64 { return powP(a, P-2) }
func modP(x int64) uint64 {
	r := x % int64(P)
	if r < 0 {
		r += int64(P)
	}
	return uint64(r)
}

func mulQ(a, b uint64) uint64 { return a * b % Q }
func addQ(a, b uint64) uint64 {
	c := a + b
	if c >= Q {
		c -= Q
	}
	return c
}
func subQ(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + Q - b
}
func negQ(a uint64) uint64 {
	if a == 0 {
		return 0
	}
	return Q - a
}
func powQ(a, e uint64) uint64 {
	r := uint64(1)
	a %= Q
	for e > 0 {
		if e&1 == 1 {
			r = r * a % Q
		}
		a = a * a % Q
		e >>= 1
	}
	return r
}
func invQ(a uint64) uint64 { return powQ(a, Q-2) }
func modQ(x int64) uint64 {
	r := x % int64(Q)
	if r < 0 {
		r += int64(Q)
	}
	return uint64(r)
}

// generic
type Field struct {
	M    uint64
	Bits uint
}

var FP = Field{P, 44}
var FQ = Field{Q, 23}

func (f Field) Mul(a, b uint64) uint64 {
	if f.M == P {
		return mulP(a, b)
	}
	return a * b % Q
}
func (f Field) Add(a, b uint64) uint64 {
	c := a + b
	if c >= f.M {
		c -= f.M
	}
	return c
}
func (f Field) Sub(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + f.M - b
}
func (f Field) Neg(a uint64) uint64 {
	if a == 0 {
		return 0
	}
	return f.M - a
}
func (f Field) Pow(a, e uint64) uint64 {
	r := uint64(1)
	for e > 0 {
		if e&1 == 1 {
			r = f.Mul(r, a)
		}
		a = f.Mul(a, a)
		e >>= 1
	}
	return r
}
func (f Field) Inv(a uint64) uint64 { return f.Pow(a, f.M-2) }
func (f Field) FromInt(x int64) uint64 {
	r := x % int64(f.M)
	if r < 0 {
		r += int64(f.M)
	}
	return uint64(r)
}
func (f Field) Centre(a uint64) int64 {
	if a > f.M/2 {
		return int64(a) - int64(f.M)
	}
	return int64(a)
}

// ---------- vector packing ----------
func packVec(vals []uint64, nbits uint) []byte {
	totalBits := uint(len(vals)) * nbits
	out := make([]byte, (totalBits+7)/8)
	var acc uint64
	var nacc uint
	pos := 0
	for _, v := range vals {
		acc |= v << nacc
		nacc += nbits
		for nacc >= 8 {
			out[pos] = byte(acc)
			pos++
			acc >>= 8
			nacc -= 8
		}
	}
	if nacc > 0 {
		out[pos] = byte(acc)
	}
	return out
}
func (f Field) Pack(vals []uint64) []byte { return packVec(vals, f.Bits) }
func (f Field) PackLen(n int) int         { return (n*int(f.Bits) + 7) / 8 }

// unpack n values; returns values and ok
func (f Field) Unpack(b []byte, n int) ([]uint64, bool) {
	if len(b) != f.PackLen(n) {
		return nil, false
	}
	out := make([]uint64, n)
	var acc uint64
	var nacc uint
	pos := 0
	mask := uint64(1)<<f.Bits - 1
	for i := 0; i < n; i++ {
		for nacc < f.Bits {
			acc |= uint64(b[pos]) << nacc
			pos++
			nacc += 8
		}
		v := acc & mask
		acc >>= f.Bits
		nacc -= f.Bits
		if v >= f.M {
			return nil, false
		}
		out[i] = v
	}
	if acc != 0 {
		return nil, false
	}
	return out, true
}

// ---------- big helpers ----------
func bigP() *big.Int { return new(big.Int).SetUint64(P) }

func shake256(data []byte, n int) []byte { return sha3.SumSHAKE256(data, n) }
