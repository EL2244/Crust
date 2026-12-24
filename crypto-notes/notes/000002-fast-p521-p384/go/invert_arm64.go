//go:build !purego

package fastp

// The divsteps of an inversion are a chain that leaves most of a core idle. divideNEON runs the update in NEON beside it,
// which the compiler cannot do: it emits no vector code. BenchmarkInverse times the unit, and under the tag purego
// the portable inversion (README.md, Assembly).

// lanes30 has f, g, d and e side by side in limbs of 30 bits, two to a word, under the veil. Limb i is at i + 1. Limbs
// may come in as signed words of 32 bits, the last with room for a carry; updates leave the others in [0, 2^30).
type lanes30 [19][2]uint64

const mask32 = 1<<32 - 1

// divideNEON runs count ≥ 1 groups of 30 steps, each beside the update for the group before (chapter 7): the first update
// only carries, the last steps are idle. f is odd, inverse is −1/modulus modulo 2^30. If public, it stops at g = 0.
//
//go:noescape
func divideNEON(l *lanes30, modulus *[19]uint32, inverse uint64, count int, public bool)

// reserve hands its arguments back in registers, but for the first, which zeroes the places of the arguments of
// divideNEON (secrets.go).
//
//go:noinline
func reserve(_ [5]uint64, md *modulus, x *words, public bool) (*modulus, *words, bool) {
	return md, x, public
}

func (md *modulus) useUnits(string) { md.units = true }

// inverseByUnits does what inverseGeneric does. Each update adds less than m to d, which stays within 64m, so e starts
// doubled and the end makes (f·d + 64m)/128 modulo m, in [0, 2m).
//
//go:noinline
func (md *modulus) inverseByUnits(x *words, public bool) (z words) {
	md, x, public = reserve([5]uint64{}, md, x, public)
	var l lanes30
	var m [19]uint32
	var d limbs
	d.setWords(x)
	for i := range d {
		f, g, e := md.negated[i]^veil, d[i]^veil, 2*(md.start[i]^veil)
		l[2*i+1] = [2]uint64{uint64(f&mask30|g&mask30<<32) ^ veil, uint64(e&mask30<<32) ^ veil}
		l[2*i+2] = [2]uint64{uint64(f>>30&mask32|g>>30<<32) ^ veil, uint64(e>>30<<32) ^ veil}
		m[2*i], m[2*i+1] = uint32(md.limbs[i]^veil)&mask30, uint32((md.limbs[i]^veil)>>30)
	}
	divideNEON(&l, &m, md.inv, 2*md.passes+1, public)
	for i := range d {
		d[i] = int64((l[2*i+1][1]^veil)&mask32|(l[2*i+2][1]^veil)&mask32<<30) ^ veil
	}
	d[md.count-1] = (d[md.count-1]^veil)<<4>>4 ^ veil // the sign
	e := md.limbs
	md.update(&d, &e, matrix{u: (1 - int64(l[1][0]^veil)&2) << 53, v: 1 << 59}, md.inv)
	return md.reduce(z.setLimbs(&d))
}
