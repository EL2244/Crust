//go:build !purego

package fastp

// zeroRegistersArm zeroes the vector registers, and the general ones but R18, R28 (g), R29, R30 and RSP.
func zeroRegistersArm()

// implementer returns the number of the core's maker, 0x61 for Apple. The system has to offer it (HasCPUID).
func implementer() uint64

// scanThree does for three limbs of four elements what the elements' scan methods do. z is the first of these limbs in
// the first element, and t in the first group. An element has limbs words, the table 4·groups ≤ 256 entries. Only the
// low byte of an index is read, so mark is ignored.
//
//go:noescape
func scanThree(z, t *uint64, limbs, groups int, digits *[4]uint16)

// words384 is P-384 on the portable field's elements where trios are off, as on Apple's cores (init in trios_arm64.go says
// why). Unlike compiled code, the units keep carries in flags and spill nothing. scan wants columns in fours.
type words384 struct{ field384 }

func newWords384(capacity int) field { return &words384{make(field384, capacity)} }

func (f *words384) scan(x, y vec, t []uint64, digits []uint16) {
	if len(t) == 0 || len(t) > 512*6 || len(t)%48 != 0 {
		panic("fastp: internal error: table out of range")
	}
	for i := 0; i < len(digits); i += 4 {
		zx, zy, d := (*[4]element384)(f.field384[x.at+i:]), (*[4]element384)(f.field384[y.at+i:]), (*[4]uint16)(digits[i:])
		for k := 0; k < 6; k += 3 {
			scanThree(&zx[0][k], &t[4*k], 6, len(t)/48, d)
			scanThree(&zy[0][k], &t[len(t)/2+4*k], 6, len(t)/48, d)
		}
		// The four digits are read as one word.
		four := uint64(d[0]) | uint64(d[1])<<16 | uint64(d[2])<<32 | uint64(d[3])<<48
		for k := range zy {
			zy[k].negate(-(four >> (16 * k) & 1))
		}
	}
}

// set, get and pick are written again, to keep their words apart from the places of addresses (secrets.go; TestSteps).
func (f *words384) set(i int, w words) { f.field384[i].setWords(&w) }

//go:noinline
func (f *words384) get(i int) (w words) {
	if i < 0 {
		apart([256]uint64{})
	}
	w = wordsApart(&f.field384[i])
	return w
}

//go:noinline
func wordsApart(x *element384) words { return x.words() }

//go:noinline
func (f *words384) pick(x, y vec, t []uint64, digits []uint16) {
	if x.n < 0 {
		apart([256]uint64{})
	}
	f.field384.pick(x, y, t, digits)
}

// at returns the first of n elements from v on, after a check that they are there.
func (f *words384) at(v vec, n int) *element384 { return &f.field384[v.at:][:n][0] }

func (f *words384) mul(d, a, b vec) {
	if d.n > 0 {
		mulWords(f.at(d, d.n), f.at(a, d.n), f.at(b, b.n), d.n, b.n)
	}
}

func (f *words384) sqr(d, a vec) {
	if d.n > 0 {
		sqrWords(f.at(d, d.n), f.at(a, d.n), d.n)
	}
}

func (f *words384) add(d, a, b vec) {
	if d.n > 0 {
		addWords(f.at(d, d.n), f.at(a, d.n), f.at(b, d.n), d.n)
	}
}

func (f *words384) sub(d, a, b vec) {
	if d.n > 0 {
		subWords(f.at(d, d.n), f.at(a, d.n), f.at(b, d.n), d.n)
	}
}

func (f *words384) double(state vec, n int) {
	if n > 0 {
		doubleWords(f.at(state, 8), n)
	}
}

func (f *words384) join(r, xs, ys, s vec) {
	if xs.n < 1 {
		panic("fastp: internal error: no column")
	}
	f.mov(s.slice(0, 4), r)
	stepsWords(f.at(s, 13), f.at(xs, xs.n), f.at(ys, xs.n), xs.n)
	f.mov(r, s.slice(0, 4))
}

// These units are in trios_arm64.s. They take and leave residues below p, n ≥ 1. A result may take the place of an
// operand, but not of a b used twice. doubleWords has its state in s[4:8] of s[:8], stepsWords R in s[:4] of s[:13].

//go:noescape
func mulWords(d, a, b *element384, n, period int)

//go:noescape
func sqrWords(d, a *element384, n int)

//go:noescape
func addWords(d, a, b *element384, n int)

//go:noescape
func subWords(d, a, b *element384, n int)

//go:noescape
func doubleWords(s *element384, n int)

//go:noescape
func stepsWords(s, x, y *element384, n int)
