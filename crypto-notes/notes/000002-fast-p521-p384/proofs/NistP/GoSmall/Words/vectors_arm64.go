// Written by vectors.py. Do not edit.

package fastp

func (f *trioFormat) carried(l *[9]uint64) (w words) {
	if f.limbs == 9 {
		for k := range l {
			l[k] += 2 * (mask58 >> (k / 8))
		}
		return (*element521)(l).words()
	}
	l[7] += 2 << 48
	for k := range 7 {
		l[k], l[k+1] = l[k]&mask48, l[k+1]+uint64(int64(l[k])>>48)
	}
	for k := range 6 { // three words from four limbs
		from, by := k+k/3, 16*(k%3)
		w[k] = l[from]>>by | l[from+1]<<(48-by)
	}
	w[6] = l[7] >> 48
	w.sub(&w, &words{0xfffffffe00000002, 1<<33 - 1, 2}) // 2·(2^384 − p)
	return w
}
func once384(z, x *words) { *z = reducer384.reduce(x) }
func once384z(z *words, x *[7]uint64) {
	var y words
	copy(y[:], x[:])
	*z = reducer384.reduce(&y)
}
var trio384 = trioFormat{limbs: 8}

func carriedTrios384(z *words, x *[9]uint64) { l := *x; *z = trio384.carried(&l) }

func negateTrios384(z, x *[8]uint64, sign uint64) {
	for k := range z {
		z[k] = (x[k] ^ sign) - sign
	}
}
func entryTrios384_4(x, y *[9]uint64, t *[64]uint64, digit uint64) { trio384.entry(x, y, t[:], uint16(digit)) }
func entryTrios384_32(x, y *[9]uint64, t *[512]uint64, digit uint64) { trio384.entry(x, y, t[:], uint16(digit)) }
func entryTrios384_128(x, y *[9]uint64, t *[2048]uint64, digit uint64) { trio384.entry(x, y, t[:], uint16(digit)) }
var trio521 = trioFormat{limbs: 9}

func carriedTrios521(z *words, x *[9]uint64) { l := *x; *z = trio521.carried(&l) }

func negateTrios521(z, x *[9]uint64, sign uint64) {
	for k := range z {
		z[k] = (x[k] ^ sign) - sign
	}
}
func entryTrios521_4(x, y *[9]uint64, t *[72]uint64, digit uint64) { trio521.entry(x, y, t[:], uint16(digit)) }
func entryTrios521_32(x, y *[9]uint64, t *[576]uint64, digit uint64) { trio521.entry(x, y, t[:], uint16(digit)) }
func entryTrios521_128(x, y *[9]uint64, t *[2304]uint64, digit uint64) { trio521.entry(x, y, t[:], uint16(digit)) }
func entryTrios521_256(x, y *[9]uint64, t *[4608]uint64, digit uint64) { trio521.entry(x, y, t[:], uint16(digit)) }
