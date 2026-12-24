// Written by vectors.py. Do not edit.

package fastp

import "math/bits"

func (f *format) carried(l *[11]uint64) (w words) {
	last := f.order[len(f.order)-1]
	over, carry := l[last]>>bits.Len64(f.mask[last]), uint64(0)
	l[last] &= f.mask[last]
	for _, k := range f.order {
		x, at := l[k]+over*f.fold[k]+carry, uint(f.at[k])
		if carry = x >> (bits.Len64(f.mask[k]) % 64); k != last {
			x &= f.mask[k]
		}
		w[at/64] |= x << (at % 64)
		w[at/64+1] |= x >> 1 >> (63 - at%64)
	}
	return w
}
func once384(z, x *words) { *z = reducer384.reduce(x) }
func once384z(z *words, x *[7]uint64) {
	var y words
	copy(y[:], x[:])
	*z = reducer384.reduce(&y)
}

func carriedPlanes384(z *words, x *[11]uint64) { l := *x; *z = planes384.carried(&l) }

func negatePlanes384(z, x *[8]uint64, sign uint64) {
	for k, b := range planes384.bias[:8] {
		z[k] = x[k]^sign + (b+1)&sign
	}
}
func entryPlanes384_8(x, y *[11]uint64, t *[128]uint64, digit uint64) { planes384.entry(x, y, t[:], uint16(digit)) }
func entryPlanes384_32(x, y *[11]uint64, t *[512]uint64, digit uint64) { planes384.entry(x, y, t[:], uint16(digit)) }
func entryPlanes384_256(x, y *[11]uint64, t *[4096]uint64, digit uint64) { planes384.entry(x, y, t[:], uint16(digit)) }
func entryPlanes384_512(x, y *[11]uint64, t *[8192]uint64, digit uint64) { planes384.entry(x, y, t[:], uint16(digit)) }
func once521(z, x *words) { *z = reducer521.reduce(x) }

func carriedPlanes521(z *words, x *[11]uint64) { l := *x; *z = planes521.carried(&l) }

func negatePlanes521(z, x *[11]uint64, sign uint64) {
	for k, b := range planes521.bias[:11] {
		z[k] = x[k]^sign + (b+1)&sign
	}
}
func entryPlanes521_8(x, y *[11]uint64, t *[176]uint64, digit uint64) { planes521.entry(x, y, t[:], uint16(digit)) }
func entryPlanes521_32(x, y *[11]uint64, t *[704]uint64, digit uint64) { planes521.entry(x, y, t[:], uint16(digit)) }
func entryPlanes521_256(x, y *[11]uint64, t *[5632]uint64, digit uint64) { planes521.entry(x, y, t[:], uint16(digit)) }
func entryPlanes521_512(x, y *[11]uint64, t *[11264]uint64, digit uint64) { planes521.entry(x, y, t[:], uint16(digit)) }
func (f *pairing) summed(l *[20]int64) (w words) {
	var carry int64
	for h := range 2 {
		for j := range f.planes {
			k := h*f.planes + j
			x, at := l[k]+f.twoP[k]+carry, uint(f.width*k)
			carry = x >> (f.width % 64) // % 64 spares a check of the count
			if k < 2*f.planes-1 {
				x &= 1<<(f.width%64) - 1
			}
			w[at/64] |= uint64(x) << (at % 64)
			w[at/64+1] |= uint64(x) >> 1 >> (63 - at%64)
		}
	}
	return w
}
var pairs384 = pairing{p: &reducer384, planes: 8, width: 24, halved: false, twoP: [20]int64{33554430, 510, 0, 0, 33554430, 33553918, 33554430, 33554430, 33554430, 33554430, 33554430, 33554430, 33554430, 33554430, 33554430, 33554430}}
func limbs384(z *[16]int64, w *words) {
	for k := range z {
		z[k] = pairs384.limb(w, k)
	}
}
func pack384(z *[8]uint64, x *[16]int64) {
	for j := range z {
		z[j] = uint64(x[j] | x[j+8]<<32)
	}
}
func unpack384(z *[20]int64, x *[10]uint64) {
	for k := range z {
		z[k] = int64(int32(x[k%8] >> (32 * (k / 8 % 2))))
	}
}



func negatePairs384(z, x *[8]uint64, sign uint64) {
	for j := range z {
		w := x[j] ^ sign
		z[j] = uint64(uint32(w-sign)) | (w>>32-sign)<<32
	}
}
func entryPairs384_4(x, y *[10]uint64, t *[64]uint64, digit uint64) { pairs384.entry(x, y, t[:], uint16(digit)) }
func entryPairs384_32(x, y *[10]uint64, t *[512]uint64, digit uint64) { pairs384.entry(x, y, t[:], uint16(digit)) }
func entryPairs384_256(x, y *[10]uint64, t *[4096]uint64, digit uint64) { pairs384.entry(x, y, t[:], uint16(digit)) }
func entryPairs384_512(x, y *[10]uint64, t *[8192]uint64, digit uint64) { pairs384.entry(x, y, t[:], uint16(digit)) }
var pairs521 = pairing{p: &reducer521, planes: 10, width: 26, halved: true, twoP: [20]int64{134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 134217726, 268435454}}
func limbs521(z *[20]int64, w *words) {
	for k := range z {
		z[k] = pairs521.limb(w, k)
	}
}
func pack521(z *[10]uint64, x *[20]int64) {
	for j := range z {
		z[j] = uint64(x[j] | x[j+10]<<32)
	}
}
func unpack521(z *[20]int64, x *[10]uint64) {
	for k := range z {
		z[k] = int64(int32(x[k%10] >> (32 * (k / 10 % 2))))
	}
}
func half521(z, x *words) { *z = *x; z.halve(&reducer521.m) }
func twice521(z, x *words) { z.add(x, x) }



func negatePairs521(z, x *[10]uint64, sign uint64) {
	for j := range z {
		w := x[j] ^ sign
		z[j] = uint64(uint32(w-sign)) | (w>>32-sign)<<32
	}
}
func entryPairs521_4(x, y *[10]uint64, t *[80]uint64, digit uint64) { pairs521.entry(x, y, t[:], uint16(digit)) }
func entryPairs521_32(x, y *[10]uint64, t *[640]uint64, digit uint64) { pairs521.entry(x, y, t[:], uint16(digit)) }
func entryPairs521_256(x, y *[10]uint64, t *[5120]uint64, digit uint64) { pairs521.entry(x, y, t[:], uint16(digit)) }
func entryPairs521_512(x, y *[10]uint64, t *[10240]uint64, digit uint64) { pairs521.entry(x, y, t[:], uint16(digit)) }
var order_woven384_0_32_32 = [32]uint16{24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven384_0_32_32(t *[512]uint64) { f.woven(t[:], 0, 32, order_woven384_0_32_32[:]) }
var order_woven384_2_34_32 = [32]uint16{24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven384_2_34_32(t *[512]uint64) { f.woven(t[:], 2, 34, order_woven384_2_34_32[:]) }
var order_woven384_2_66_64 = [64]uint16{48, 49, 53, 52, 50, 51, 55, 54, 22, 23, 19, 18, 20, 21, 17, 16, 56, 57, 61, 60, 58, 59, 63, 62, 30, 31, 27, 26, 28, 29, 25, 24, 40, 41, 45, 44, 42, 43, 47, 46, 14, 15, 11, 10, 12, 13, 9, 8, 32, 33, 37, 36, 34, 35, 39, 38, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven384_2_66_64(t *[1024]uint64) { f.woven(t[:], 2, 66, order_woven384_2_66_64[:]) }
var order_woven384_80_120_32 = [32]uint16{24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven384_80_120_32(t *[512]uint64) { f.woven(t[:], 80, 120, order_woven384_80_120_32[:]) }
var order_woven521_0_32_32 = [32]uint16{24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven521_0_32_32(t *[640]uint64) { f.woven(t[:], 0, 32, order_woven521_0_32_32[:]) }
var order_woven521_2_34_32 = [32]uint16{24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven521_2_34_32(t *[640]uint64) { f.woven(t[:], 2, 34, order_woven521_2_34_32[:]) }
var order_woven521_2_66_64 = [64]uint16{48, 49, 53, 52, 50, 51, 55, 54, 22, 23, 19, 18, 20, 21, 17, 16, 56, 57, 61, 60, 58, 59, 63, 62, 30, 31, 27, 26, 28, 29, 25, 24, 40, 41, 45, 44, 42, 43, 47, 46, 14, 15, 11, 10, 12, 13, 9, 8, 32, 33, 37, 36, 34, 35, 39, 38, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven521_2_66_64(t *[1280]uint64) { f.woven(t[:], 2, 66, order_woven521_2_66_64[:]) }
var order_woven521_80_120_32 = [32]uint16{24, 25, 29, 28, 26, 27, 31, 30, 14, 15, 11, 10, 12, 13, 9, 8, 16, 17, 21, 20, 18, 19, 23, 22, 6, 7, 3, 2, 4, 5, 1, 0}
func (f *pairs) woven521_80_120_32(t *[640]uint64) { f.woven(t[:], 80, 120, order_woven521_80_120_32[:]) }
