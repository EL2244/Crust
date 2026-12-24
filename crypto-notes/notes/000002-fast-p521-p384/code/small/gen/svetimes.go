package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
	"strings"
)

// [k]P on P-384 in SVE2, by windows of six bits and one table (chapter 4), on the products of sve384.go.
//
// K is the odd one of k and n − k, but n + 102 in place of n − 102. The bits of u = (K >> 1) + 2^383 give 64 digits
// d = 2w − 63, six bits w each, with K = Σ d·64^i. All are odd, and the highest is positive. The table has P, 3P, …, 63P
// over one denominator f (svetable.go). R begins as the entry of the highest digit. Each further digit takes six
// doublings and gives T − R for its entry T, so every other entry is negated, and the end has −[K]P.
//
// No step meets an exception, for 1 ≤ k ≤ n − 1 and P of order n (chapter 6; p384Six in Scalar/WindowSchemes.lean):
//   - the table divides by 2y of multiples up to 24, and by differences of x of cP and jP with 0 < c ± j < 64;
//   - no point has order two;
//   - an addition takes d and 64m, for the value m ≥ 1 of the digits above. One is odd and one even, and but for the last
//     digit 64m + |d| < n, so 64m ≠ ±d modulo n;
//   - the last has 64m + d = K, which is not n or 2n. 64m − d = K − 2d = n needs d = (K mod 128) − 64 = −51, since
//     n = 115 modulo 128, and so K = n − 102. K = n + 102 has d = 25 and K − 2d = n + 52.
//
// Branches and addresses depend on counters alone. Besides those in sve.go, tbl, ushl, cmtst and ld1r see secrets; they
// are in the list of tests/step_a64.h. The machine sets DIT before the call and clears the stack after it. The steps
// are those of Models/P384Sve/Progs.lean, and Routines/A64/P384Sve/Top.lean has the theorem on the text.
const exceptional384 = 102

// oneException384 checks the last case, also for times384.go.
func oneException384(order []big.Word) {
	for d := -63; d < 64; d += 2 { // K = n + 2d is below n only for d < 0
		require((int((order[0]+big.Word(2*d))&127)-64 == d && d < 0) == (2*d == -exceptional384), "another value is to be avoided")
	}
	require(order[0] > exceptional384 && order[0]+exceptional384 > exceptional384 && (order[0]+exceptional384)&127-64 == 25, "n + 102 does not serve")
}

// The frame, in bytes from {mem}. Below it lie the signs of the 64 digits.
const (
	sveSigns    = 64
	sveScratch  = 2560               // of plans
	svePlaces   = sveScratch         // twelve addresses for Ltimes384s_three
	sveOperands = svePlaces + 12*8   // and nine operands
	sveZero     = sveOperands + 9*64 //
	sveScale    = sveZero + 64       // f
	sveNumber   = sveScale + 64      // u, and two words of zeros; then the number 1 (sveOne)
	sveIndex    = sveNumber + 64     // see digitsSVE
	sveResult   = sveIndex + 128     // the address of R
	sveMinus    = sveResult + 8      // see recodeSVE
	sveRing     = 512                // parked words lie below the state
	sveState    = sveMinus + 8 + sveRing
	sveTable    = sveState + 960   // later room for the start and the end
	sveEntries  = sveTable + 64*64 // of all digits; before that, room for making the table
	sveFrame    = sveSigns + sveEntries + 64*128
)

func units(lo, hi int64) extent { return between(lo<<44, hi<<44) } // sixteenths of 2^48

// A chainSVE writes steps on the state (n, t, m, W, z). It stands for X = m/3, N = 2Y = −n and Z = z, and has the
// numerator L = 3X² + aZ⁴ of the tangent as 2L = n² + W − t², where both squares are one product in two lanes (chapter 2).
// Pairs are named by their lanes; a dot marks one that does not count.
// What is added to one lane alone goes to the first, since low loads a word there, beside zero.
type chainSVE struct {
	*plan
	lanes, words                           *side
	z, rest, W, zz, tn, m, Ag, pair, other shelf
	lines                                  byHand
}

// The steps are placed by hand. TestTimesSVE compares their text with the lines, and TestPairsOnCurve these with the curve.
const (
	// The slope is L/(NZ), and the next Z is z·2n = −2NZ. A = −2L, and the next X is Q − 8X·g.
	pairsBegin = `scalar: z = 2*z*n
		B, g = t*t - W, n*n; A ~ B - g
		scalar: G = g*g
		Q, u = A*A, 4*g*m; w ~ u - Q; m ~ Q - 2*w
		`
	// dbl-pairs-2m6s, with 3X for X and other signs. The next n is −2w·A − 8G. The next L is 3X² + 16G·(L − 3X²) with the
	// new X first, which comes to s + A·n.
	pairsDouble = pairsBegin + `a, s = (w + A)*(w + A) - Q + 8*G, w*w
		n ~ s - a; t ~ A - n; W ~ Q + 2*s`
	// dbl-pairs-last-3m4s, with v = −n, and then T − R by madd-two-lane-9m3s for the entry (X, N) = (3x, 18y) of T. The slope
	// is r/(6h·z), and the next X is Q − J − 24I·m. The next L is s + r·n, since T and R lie on the curve (chapter 3).
	pairsSeam = pairsBegin + `scalar: zz = z*z
		v, Nz = 2*A*w + 8*G, z*N
		r, h = zz*Nz + 9*v, zz*X - m
		Q, I = r*r, h*h
		scalar: z = 6*z*h
		D, J = 12*I*(h + 3*m) - Q, 12*I*h; m ~ Q - J - 2*D
		scalar: s = D*(D + J); scalar: W ~ Q + 2*s
		a, b = -2*D*r, -18*J*v; n ~ a + b; t ~ n - r`
)

var wideJ, wideA, wideN, wideM, wideW = units(-2, 18), units(-18, 18), units(-36, 36), units(-56, 56), units(-40, 56)

func newChain(order string, by pace) *chainSVE {
	c := &chainSVE{plan: &plan{order: order, pace: by, to: sveScratch, scratch: 1024}}
	c.lanes, c.words = c.sides()
	c.lanes.ring, c.words.ring = c.ring("{mem}", "q", 0, 16), c.ring("{d}", "x", -sveRing, 8)
	at := 0
	for i, r := range []*shelf{&c.z, &c.rest, &c.W, &c.zz, &c.tn, &c.m, &c.Ag, &c.pair, &c.other} {
		*r = shelf{c.plan, "{d}", []string{"z", "r", "W", "zz", "tn", "·m", "Ag", "x", "y"}[i], at, 8 + 8*oneIf(i > 2)}
		at += 8 * r.step
	}
	require(sveState+at == sveTable, "the state has another size")
	return c
}

// A shelf has limbs of one element or of a pair, step bytes apart. The loops are too long for the core's cache of decoded
// instructions, so their number counts, and neighbours are loaded and stored two at a time.
type shelf struct {
	*plan
	base, name string
	at, step   int
}

func (r shelf) places(from, bytes int) (list []any) {
	for at := from; at < from+bytes; at += 8 {
		list = append(list, fmt.Sprint(r.base, r.at+at))
	}
	return list
}

func (r shelf) set(width string, x []*planned) {
	for k := 0; k < len(x); k += 2 {
		r.store(fmt.Sprintf("stp %s@, %[1]s@, [%s, #%d]", width, r.base, r.at+r.step*k), r.places(r.step*k, 2*r.step), x[k], x[k+1])
	}
}

// get loads pairs (q), words (x), or words to the first lane beside zero (d). lane picks the word of a pair.
func (r shelf) get(width string, lane int, e extent) factor {
	spare := map[int]*planned{}
	if width == "d" {
		e = e.or(between(0, 0))
	}
	return func(k int) *planned {
		x, y := &planned{extent: e, vector: width != "x"}, spare[k]
		if delete(spare, k); y != nil {
			later := r.list[slices.Index(r.list, y.by)+1:]
			require(!slices.ContainsFunc(later, func(s *instr) bool {
				return s.pipe == pipeStore && slices.ContainsFunc(s.places, func(at any) bool { return slices.Contains(y.by.places, at) })
			}), "a stale limb")
			return y
		} else if width != "q" && r.step == 16 {
			r.load(fmt.Sprintf("ldr %s@, [%s, #%d]", width, r.base, r.at+16*k+8*lane), []*planned{x}, r.places(16*k+8*lane, 8))
			return x.called("%s%d", r.name, k)
		}
		two := []*planned{x, {extent: e, vector: x.vector}}
		r.load(fmt.Sprintf("ldp %s@, %[1]s@, [%s, #%d]", width, r.base, r.at+r.step*(k&^1)), two, r.places(r.step*(k&^1), 2*r.step))
		two[0].called("%s%d", r.name, k&^1)
		spare[k^1] = two[1-k%2]
		return two[k%2]
	}
}

func (r shelf) pair(e extent) factor           { return r.get("q", 0, e) }
func (r shelf) word(lane int, e extent) factor { return r.get("x", lane, e) }
func (r shelf) low(lane int, e extent) factor  { return r.get("d", lane, e) }

// ring parks values in 64 places that ldp reaches, one after the other, and stops if one is taken again too soon.
func (c *chainSVE) ring(base, width string, from, step int) func([]*planned) factor {
	used := 0
	return func(x []*planned) factor {
		if used%64+len(x) > 64 {
			used += 64 - used%64
		}
		first, r := used, shelf{c.plan, base, "", from + step*(used%64), step}
		used += len(x)
		r.set(width, x)
		get := r.get(width, 0, extent{})
		return func(k int) *planned {
			require(used <= first+64, "parked for too long")
			y := get(k)
			y.extent, y.name = x[k].extent, x[k].name
			return y
		}
	}
}

// fromTop makes n limbs, the highest first.
func fromTop(n int, limb factor) []*planned {
	x := make([]*planned, n)
	for k := n - 1; k >= 0; k-- {
		x[k] = limb(k)
	}
	return x
}
func eight(limb factor) []*planned { return fromTop(8, limb) }

// swap is (a1 | b0), first is (a0 | b1) in the place of b, and second the same in the place of a.
func (s *side) swap(a, b *planned) *planned {
	return s.op(pipeVector, true, a.or(b.extent), "ext v@.16b, v@.16b, v@.16b, #8", a, b)
}
func (s *side) first(a, b *planned) *planned {
	return s.change(pipeVector, a.or(b.extent), "mov v@.d[0], v@.d[0]", b, a)
}

func (s *side) second(a, b *planned) *planned {
	return s.change(pipeVector, a.or(b.extent), "mov v@.d[1], v@.d[1]", a, b)
}

// times is a·b, or a² if b is nil. a is the factor that is moved up, and less is taken off before the fold.
func (s *side) times(name string, a, b, less factor) []*planned {
	s.heading(name)
	square, with := b == nil, []func(int, *planned) *planned{}
	if square {
		b = a
	}
	if less != nil {
		with = append(with, func(k int, w *planned) *planned { return s.sub(w, less(k)) })
	}
	return s.product384(a, b, square, with...)
}

// begin gives (Q | u), (w | −w) and G. Shelves check the ranges of what is stored and loaded.
func (c *chainSVE) begin(text string) (r, w, gg []*planned) {
	c.lines = handOf(text)
	l, s, fresh, old := c.lanes, c.words, sve384.fresh, c.m.pair(wideM)
	c.z.set("x", allWithin(s.times(c.lines.next("z", "z"), c.z.word(0, fresh), func(k int) *planned { n := c.tn.word(1, wideN)(k); return s.add(n, n) }, nil), fresh))
	r = l.times(c.lines.next("Ag", "B A"), c.tn.pair(wideN), nil, c.W.low(0, wideW))
	zero := l.op(pipeVector, true, between(0, 0), "movi v@.16b, #0")
	c.Ag.set("q", eight(func(k int) *planned { return l.sub(r[k], l.swap(r[k], zero)) }))
	Ag, A := c.Ag.pair(wideA), c.Ag.low(0, wideA)
	gg = s.times(c.lines.next("gg", "G"), c.Ag.word(1, wideA), nil, nil)
	r = l.times(c.lines.next("Q", "Q w m"), Ag, func(k int) *planned { return l.first(A(k), l.shl(old(k), 2)) }, nil)
	m := make([]*planned, 8)
	w = eight(func(k int) *planned {
		swapped := l.swap(r[k], r[k])
		w := l.sub(swapped, r[k])
		m[k] = l.addUp(swapped, w, 1)
		return w
	})
	c.m.set("q", allWithin(m, wideM))
	return r, w, gg
}

func (c *chainSVE) double() {
	l, fresh, A := c.lanes, sve384.fresh, c.Ag.low(0, wideA)
	r, w, gg := c.begin(pairsDouble)
	c.pair.set("q", r)
	a := l.soon(eight(func(k int) *planned { return l.add(w[k], A(k)) }), 4)
	c.rest.set("x", eight(func(k int) *planned { return c.words.subUp(c.pair.word(0, fresh)(k), gg[k], 3) }))
	r = l.times(c.lines.next("s", "a"), a, nil, c.rest.low(0, units(-160, 160)))
	c.heading(c.lines.next("the next tn and W", "n t W"))
	W, Q := make([]*planned, 8), c.pair.pair(fresh)
	c.tn.set("q", allWithin(eight(func(k int) *planned {
		swapped := l.swap(r[k], r[k])
		W[k] = l.addUp(Q(k), swapped, 1)
		return l.add(l.sub(r[k], swapped), A(k))
	}), wideN))
	c.W.set("d", allWithin(W, wideW))
	c.lines.done()
}

// seam finds the entry (X | N) at {a}.
func (c *chainSVE) seam() {
	l, s, fresh := c.lanes, c.words, sve384.fresh
	_, w, gg := c.begin(pairsSeam)
	entry := shelf{c.plan, "{a}", "XN", 0, 16}.pair(entryRange)
	minus := &planned{extent: between(-1, 0), vector: true}
	c.load("ld1r {v@.16b}, [{sign}]", []*planned{minus}, nil)
	b := l.soon(eight(func(k int) *planned { // the look-up has left −N − 1 for −N
		return l.first(l.add(w[k], w[k]), l.sub(entry(k), minus))
	}), 4)
	c.rest.set("x", eight(func(k int) *planned { return s.subUp(s.number(0), gg[k], 3) }))
	for k, x := range s.times(c.lines.next("zz", "zz"), c.z.word(0, fresh), nil, nil) {
		c.store(fmt.Sprintf("stp x@, x@, [{d}, #%d]", c.zz.at+16*k), c.zz.places(16*k, 16), x, x)
	}
	Ag, z := c.Ag.pair(wideA), c.z.low(0, fresh)
	r := l.times(c.lines.next("v", "v"), func(k int) *planned { return l.zip(0, Ag(k), z(k)) }, b,
		c.rest.low(0, units(-160, 160)))
	c.rest.set("d", eight(func(k int) *planned { return l.neg(l.addUp(r[k], r[k], 3)) }))
	v9 := c.rest.low(0, units(-160, 160)) // −9v
	b = l.soon(eight(func(k int) *planned { return l.swap(r[k], entry(k)) }), 4)
	m := c.m.pair(wideM)
	r = l.times(c.lines.next("rh", "r"), c.zz.pair(fresh), b, func(k int) *planned { return l.first(v9(k), m(k)) })
	c.pair.set("q", r)
	rh := c.pair.pair(fresh)
	r = l.times(c.lines.next("QI", "Q"), l.soon(r, 4), nil, nil)
	c.other.set("q", r)
	c.z.set("x", allWithin(s.times(c.lines.next("z", "z"), c.z.word(0, fresh), func(k int) *planned {
		h := c.pair.word(1, fresh)(k)
		return s.shl(s.addUp(h, h, 1), 1)
	}, nil), fresh))
	// (3I | 3I)·4(h + 3m | h): the large columns leave larger carries
	thrice := func(x *planned) *planned { return l.addUp(x, x, 1) }
	r = l.times(c.lines.next("DJ", "D"),
		l.soon(eight(func(k int) *planned { return thrice(l.zip(1, r[k], r[k])) }), 4), func(k int) *planned {
			x := rh(k)
			return l.shl(l.add(l.zip(1, x, x), thrice(c.m.low(1, wideM)(k))), 2)
		}, c.other.low(0, fresh))
	c.Ag.set("q", r)
	c.heading(c.lines.next("m", "m"))
	QI := c.other.pair(fresh)
	c.m.set("q", allWithin(eight(func(k int) *planned {
		x := QI(k)
		return l.sub(l.swap(x, x), l.addUp(r[k], l.swap(r[k], r[k]), 1))
	}), wideM))
	D, J := c.Ag.word(0, wideJ), c.Ag.word(1, wideJ)
	ss := s.times(c.lines.next("s", "s W"), D, func(k int) *planned { return s.add(D(k), J(k)) }, nil)
	c.W.set("x", allWithin(eight(func(k int) *planned { return s.addUp(c.other.word(0, fresh)(k), ss[k], 1) }), wideW))
	rv := l.park(eight(func(k int) *planned { return l.zip(0, l.neg(rh(k)), v9(k)) })...) // (−r | −9v)
	r = l.times(c.lines.next("n", "a n t"), c.Ag.pair(wideJ), func(k int) *planned { x := rv(k); return l.add(x, x) }, nil)
	c.tn.set("q", allWithin(eight(func(k int) *planned {
		return l.sub(l.add(r[k], l.swap(r[k], r[k])), c.pair.low(0, fresh)(k))
	}), wideN))
	c.lines.done()
}

// subUp returns a − b·2^n in general registers.
func (s *side) subUp(a, b *planned, n int) *planned {
	return s.op(pipeWord, false, a.plus(b.up(n).negated()).fits(), fmt.Sprintf("sub x@, x@, x@, lsl #%d", n), a, b)
}

// transposed turns sixteen vectors of sixteen bytes about the diagonal.
func (s *side) transposed(r []*planned, width int) []*planned {
	if len(r) == 1 {
		return r
	}
	var half [2][]*planned
	for k := 0; k < len(r); k += 2 {
		for h := range half {
			text := fmt.Sprintf("zip%d v@.%s, v@.%[2]s, v@.%[2]s", h+1, []string{"16b", "8h", "4s", "2d"}[width])
			half[h] = append(half[h], s.op(pipeVector, true, extent{}, text, r[k], r[k+1]))
		}
	}
	return append(s.transposed(half[0], width+1), s.transposed(half[1], width+1)...)
}

func (s *side) bytes(name string, in ...*planned) *planned {
	text := map[bool]string{true: " v@.16b, {v@.16b}, v@.16b", false: " v@.16b, v@.16b, v@.16b"}[name == "tbl"]
	return s.op(pipeVector, true, extent{}, name+text, in...)
}

func (s *side) loaded(format string, args ...any) *planned {
	x := &planned{extent: sve384.fresh, vector: true}
	s.load(fmt.Sprintf(format, args...), []*planned{x}, nil)
	return x
}

// digitsSVE writes for each digit the number (|d| − 1)/2 of its entry, the same less 16, and a byte of ones if the entry
// is to be negated. Sixteen digits take twelve bytes of u, and each lies within two of them.
func digitsSVE(f *file) (pool [3][16]byte) {
	for i := range 16 {
		pool[0][i], pool[1][i], pool[2][i] = byte(6*(15-i/2)/8+i%2), byte(6*(7-i/2)/8+i%2), byte(-(6*(15-i/2)%8)*(1-i%2))
	}
	s, _ := (&plan{to: sveScratch}).sides()
	same := func(lanes string, x int) *planned {
		return s.op(pipeVector, true, extent{}, fmt.Sprintf("movi v@.%s, #%d", lanes, x))
	}
	for c := range 4 {
		u, half := s.loaded("ldur q@, [{a}, #%d]", 36-12*c), [2]*planned{}
		for h := range half {
			half[h] = s.op(pipeShift, true, extent{}, "ushl v@.8h, v@.8h, v@.8h", s.bytes("tbl", u, s.loaded("ldr q@, [{d}, #%d]", 16*h)), s.loaded("ldr q@, [{d}, #32]"))
		}
		w := s.bytes("uzp1", half[0], half[1])
		plus := s.bytes("cmtst", w, same("16b", 32))
		index := s.bytes("bic", same("16b", 31), s.bytes("eor", w, plus)) // w − 32, or 31 − w
		s.put(index, sveIndex+16*c)
		s.put(s.bytes("sub", index, same("16b", 16)), sveIndex+16*c+64)
		s.store(fmt.Sprintf("stur q@, [{mem}, #%d]", 16*c-sveSigns), []any{-c - 1}, s.bytes("eor", plus, same("8h", 255)))
	}
	s.write(f)
	return pool
}

// entryRange holds 3X, 9N and −9N − 1.
var entryRange = sve384.fresh.times(between(-9, 9)).plus(between(-1, 0))

// lookUpSVE writes one limb of all entries, from the table at {a} to the rooms at {d}. Plane b has byte b of (3X | 9N) for
// sixteen multiples. tbl gives zero for an index beyond them, so two planes serve all 32, and every byte is read.
func lookUpSVE(f *file) {
	const planes = sveScratch - 512
	s, _ := (&plan{to: planes}).sides()
	for g := range 2 {
		var rows []*planned
		for j := 16 * g; j < 16*g+16; j++ {
			n, x := s.loaded("ldr d@, [{a}, #%d]", 128*j), s.loaded("ldr d@, [{a}, #%d]", 128*j+64)
			rows = append(rows, s.zip(0, s.addUp(x, x, 1), s.addUp(n, n, 3)))
			rows[j%16].within(entryRange)
		}
		for b, x := range s.transposed(rows, 0) {
			s.put(x, planes+32*b+16*g)
		}
	}
	s.write(f)
	f.op("sub {sign}, {mem}, #%d", sveSigns)
	f.line("Ltimes384s_sixteen:")
	s, _ = (&plan{to: planes}).sides()
	low, high := s.loaded("ldr q@, [{sign}, #%d]", sveSigns+sveIndex), s.loaded("ldr q@, [{sign}, #%d]", sveSigns+sveIndex+64)
	minus, picked := s.loaded("ldr q@, [{sign}]"), []*planned{}
	for b := range 16 {
		x := s.bytes("orr", s.bytes("tbl", s.loaded("ldr q@, [{mem}, #%d]", planes+32*b), low), s.bytes("tbl", s.loaded("ldr q@, [{mem}, #%d]", planes+32*b+16), high))
		if b >= 8 {
			x = s.bytes("eor", x, minus)
		}
		picked = append(picked, x)
	}
	for k, x := range s.transposed(picked, 0) {
		s.store(fmt.Sprintf("str q@, [{d}, #%d]", 128*k), []any{-k}, x)
	}
	s.write(f)
	f.ops("add {d}, {d}, #2048", "add {sign}, {sign}, #16", "sub x4, {mem}, {sign}", "cbnz x4, Ltimes384s_sixteen", "sub {d}, {d}, #2, lsl #12")
}

// recodeSVE writes u, and all ones to sveMinus if K is −k. It leaves the address of u in {a}, for digitsSVE.
func recodeSVE(f *file) {
	k, other, n := xs(4, 6), xs(10, 6), elliptic.P384().Params().N.Bits()
	oneException384(n)
	f.op("add x3, {d}, #48")
	oddScalar(f, k, "x3")
	words(f, "ld", other, "x3", 0)
	f.note("n − %d is taken as −(n + %[1]d); neither sum carries", exceptional384)
	f.op("sub x10, x10, #%d", exceptional384)
	f.op("eor x10, x10, x4")
	for i := 1; i < 6; i++ {
		f.op("eor %s, %[1]s, %s", other[i], k[i])
		f.op("orr x10, x10, %s", other[i])
	}
	f.ops("cmp x10, #0", "csinv x10, xzr, xzr, ne", "eor {flip}, {flip}, x10", fmt.Sprintf("mov x11, #%d", 2*exceptional384), "and x11, x11, x10", "add x4, x4, x11")
	halved384(f, k)
	f.ops(fmt.Sprintf("str {flip}, [{mem}, #%d]", sveMinus),
		fmt.Sprintf("add {a}, {mem}, #%d", sveNumber))
	words(f, "st", append(k, zeros(2)...), "{a}", 0)
}

func times384SVE(f *file) {
	const name = "Lfastp384_core_mul_sve2_int"
	unit(f, "sign=x27 flip=x16 c=x14", "R = [k]P for 1 ≤ k ≤ n − 1, as f(R, k, P): Jacobian, in words.", sve384.format, zAndV, legend, sve384.legend)
	f.line("\t.p2align 6\n%s_from:\n%[1]s:", name)
	openFrame(f, name, sveFrame)
	f.ops(fmt.Sprintf("add {mem}, sp, #%d", sveSigns), fmt.Sprintf("str x0, [{mem}, #%d]", sveResult), "address {d}, Ltimes384s_pool",
		"ptrue p0.d, vl2")
	f.line("Ltimes384s_recode:")
	recodeSVE(f)
	f.line("Ltimes384s_cut:")
	point(f, "{n}", sveEntries)
	for i := range 3 {
		words(f, "ld", xs(4, 6), "x2", 48*i)
		for j, x := range xs(10, 8) {
			cutLimb(f, x, xs(4, 6), 48, j)
		}
		words(f, "st", xs(10, 8), "{n}", 64*i)
	}
	f.line("Ltimes384s_digits:")
	pool := digitsSVE(f)

	f.line("Ltimes384s_table:")
	f.op("mov {d}, {n}")
	point(f, "{a}", sveTable)
	sveLists, sveGiven = nil, nil
	bases := map[string]int{"{mem}": 0, "{n}": sveTable} // of the start and the end
	g := &listing{bases: map[string]int{"{mem}": 0, "{d}": sveEntries, "{a}": sveTable}}
	limb := between(0, 1<<48-1)
	oddMultiples(g, g.given("{d}", 0, limb), g.given("{d}", 64, limb), g.given("{d}", 128, limb))
	g.write(f, "{d}", 192)
	f.op("mov {n}, #8")
	f.line("Ltimes384s_limb:")
	lookUpSVE(f)
	f.ops("add {a}, {a}, #8", "add {d}, {d}, #16", "sub {n}, {n}, #1", "cbnz {n}, Ltimes384s_limb")

	// Entries are affine points on y² = x³ − 3f⁴x + bf⁶, where the chain runs; f comes back at the end. For the entry
	// (X, N) = (3x, 18y) and z = 3, the start has m = 3·9x, n = t = −27·2y, and W = 2L = 6(9x)² − 6(3f)⁴.
	f.line("Ltimes384s_start:")
	f.note("pairs-beside-start: x0 is the state, x1 the entry, x3 room where the table was")
	f.ops("sub {n}, {a}, #64", "sub {a}, {d}, #128", fmt.Sprintf("add {d}, {mem}, #%d", sveState))
	var c *chainSVE
	place := func(i int) *planned {
		x := c.op(pipeWord, false, extent{}, fmt.Sprintf("add x@, {n}, #%d", 64*i))
		x.address = true
		return x
	}
	given := func(i int, pair factor) (blend, blend) { // takes a pair apart, to the places i and i + 1
		x := eight(pair)
		c.lanes.apart(x, place(i), place(i+1))
		return g.given("{n}", 64*i, x[0].extent), g.given("{n}", 64*i+64, x[0].extent)
	}
	c, g = newChain("", pace{}), &listing{bases: bases}
	X, N := given(0, shelf{c.plan, "{a}", "XN", 0, 16}.pair(entryRange))
	c.write(f)
	g.let("X N f", X, N, g.given("{mem}", sveScale, sve384.fresh))
	for i, name := range []string{"n", "m", "W", "z"} {
		g.into(name, "{n}", 128+64*i)
	}
	g.run("ff = f*f; m = _9*X; n = _3*(-N); mX = m*X; k = _486*ff; W = -ff*k + 6*mX; z = _3*_1")
	g.write(f, "{n}", 384)
	c = newChain("", pace{})
	for i, r := range []shelf{c.tn, c.m, c.W, c.z} {
		r.set("qqdd"[i:i+1], allWithin(c.lanes.together(place(2+i), place(2+i), 8, sve384.fresh), []extent{wideN, wideM, wideW, sve384.fresh}[i]))
	}
	c.write(f)

	f.op("sub {sign}, {mem}, #63")
	f.line("Ltimes384s_digit:")
	f.ops("add {a}, {a}, #128", "mov {n}, #5")
	f.line("\t.p2align 5\nLtimes384s_double:")
	c = newChain("double384", pace{6, 4, 24, 32, 3, 4})
	c.double()
	c.write(f)
	f.ops("sub {n}, {n}, #1", "cbnz {n}, Ltimes384s_double")
	f.line("Ltimes384s_seam:")
	c = newChain("seam384", pace{6, 4, 72, 16, 1, 4})
	c.seam()
	c.write(f)
	f.ops("add {sign}, {sign}, #1", "sub {n}, {mem}, {sign}", "cbnz {n}, Ltimes384s_digit")
	f.line("Ltimes384s_end:")
	// The state is −[K]P = (m/3, −n/2, z·f). Scaled by 6, [K]P is (36m/3, 216n/2, 6z·f).
	f.note("the end: (12m, ±108n, 6z·f), with a minus if K is −k")
	point(f, "{n}", sveTable)
	c, g = newChain("", pace{}), &listing{bases: bases}
	mm, tn := c.m.pair(wideM), c.tn.pair(wideN)
	m, n := given(0, func(k int) *planned { return c.lanes.zip(1, mm(k), tn(k)) })
	z, _ := given(2, c.z.low(0, sve384.fresh))
	c.write(f)
	const half216 = 108
	f.ops(fmt.Sprintf("ldr {flip}, [{mem}, #%d]", sveMinus), fmt.Sprint("mov x4, #", half216), "eor x4, x4, {flip}", "sub x4, x4, {flip}")
	words(f, "st", append([]string{"x4"}, zeros(7)...), "{n}", 448)
	g.let("m n z", m, n, z)
	for i, name := range []string{"X", "Y", "Z"} {
		g.into(name, "{n}", 256+64*i)
	}
	g.run("X = _12*m")
	g.let("s", g.given("{n}", 448, between(-half216, half216)))
	g.run("Y = s*n")
	g.let("f", g.given("{mem}", sveScale, sve384.fresh))
	g.run("Z = 6*z*f")
	g.write(f, "{n}", 512)
	sve384.fresh.within(units(-31, 31)) // as join384 wants it: below 2^49 a limb, and so below 3p
	f.ops("add {a}, {n}, #256", fmt.Sprintf("ldr {d}, [{mem}, #%d]", sveResult), "mov {n}, #3")
	f.line("Ltimes384s_join:")
	w := xs(5, 8)
	words(f, "ld", w, "{a}", 0)
	join384(f)
	f.note("The second pass has begun below 2^384 + 8·(2^384 − p), so words with a carry in x11 are small, and take 2^384 − p")
	f.ops("sub x12, x11, x11, lsl #32", "sub x13, xzr, x11", "lsr x13, x13, #32")
	chain(f, "add", w[:6], w, []string{"x12", "x13", "x11", "xzr", "xzr", "xzr"})
	words(f, "st", w[:6], "{d}", 0)
	f.ops("add {a}, {a}, #64", "add {d}, {d}, #48", "sub {n}, {n}, #1", "cbnz {n}, Ltimes384s_join")

	closeFrame(f, sveFrame)
	f.line("\t.p2align 5\nLtimes384s_run:\n\t.cfi_startproc")
	runSVE(f)
	f.line("\t.cfi_endproc\n%s_to:\n\trodata\n\t.p2align 4\nLtimes384s_pool:", name)
	for _, row := range pool {
		f.line("\t.byte %s", listedBytes(row[:]))
	}
	for _, x := range elliptic.P384().Params().N.Bits() {
		f.line("\t.quad %#x", x)
	}
	for i, rows := range sveLists {
		f.line("Ltimes384s_list%d:", i)
		f.note("a remark follows the rows of its turn")
		remark := ""
		for _, row := range rows {
			if row[0] == 'v' {
				remark += "; " + row
			} else if f.line("\t.quad %s", row); remark != "" && (strings.Contains(row, ",") || len(row) == 1) {
				f.note("%s", strings.TrimPrefix(remark, "; "))
				remark = ""
			}
		}
	}
	f.line("\t.text")
}

func listedBytes(b []byte) string {
	text := fmt.Sprint(b[0])
	for _, x := range b[1:] {
		text += fmt.Sprint(", ", x)
	}
	return text
}
