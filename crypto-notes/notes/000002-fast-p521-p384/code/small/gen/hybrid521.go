package main

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
)

// P-521 with products in general registers and all else in NEON (chapter 9). An element has nine limbs at the bits 58i,
// in five vectors: (1, 2), (4, 5), (7, 8), (0, 3) and (6, nothing). Factors lie in memory times 8, so a column c is summed
// as 64c in two words: the upper is c >> 58, and the lower, shifted down by 6, is c mod 2^58.
type hybrid struct {
	*plan
	pool  *[][2]uint64           // constants, at {pool}
	have  map[[2]uint64]*planned // those loaded for the sum at hand
	bases map[int]string         // registers that hold addresses, see leaf
	times int                    // the last sum has 2^times·p, or none for −1
	near  map[int]string         // registers that point into the frame, by their offsets
}

var limbInLane = [9]int{1, 2, 4, 5, 7, 8, 0, 3, 6}

// fiveVectors are five vectors that hold the limbs modulo 2^64, and the integers for which these stand.
type fiveVectors struct {
	v [5]*planned
	r [9]extent
}

func bitsOf521(i int) int { return 58 - oneIf(i == 8) }

func unsigned(bits int) extent {
	return extent{big.NewInt(0), new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bits)), big.NewInt(1))}
}

// above gives the ranges from zero to so much above the limbs of p. A carry leaves tight limbs.
func above(more int64) (r [9]extent) {
	for i := range r {
		r[i] = unsigned(bitsOf521(i)).plus(between(0, more))
	}
	return r
}

var tightLimbs = above(128)

func limbsWithin(a, b [9]extent) {
	for i := range a {
		a[i].within(b[i])
	}
}

var fiveAt = steps(0, 16, 5)

func stored521(at int, r [9]extent) func(*hybrid) *fiveVectors {
	return func(h *hybrid) *fiveVectors { return &fiveVectors{[5]*planned(h.vectors(at, 5)), r} }
}

// result writes coordinate i of R at {row}, as nine limbs in a row, in the range that gen/a64routines.go takes.
func (h *hybrid) result(x *fiveVectors, i int) {
	limbsWithin(x.r, [9]extent(slices.Repeat([]extent{unsigned(62)}, 9)))
	for k, v := range append(x.v[:], h.ext(x.v[3], x.v[3])) {
		at := 72*i + 8*[]int{1, 4, 7, 0, 6, 3}[k]
		h.store(fmt.Sprintf("stur %c@, [{row}, #%d]", "qd"[k/3], at), []any{fmt.Sprint("R", at)}, v)
	}
}

func (h *hybrid) vec(kind pipe, text string, in ...*planned) *planned {
	return h.op(kind, true, extent{}, text, in...)
}
func (h *hybrid) two(name string, a, b *planned) *planned {
	return h.vec(pipeVector, name+" v@.2d, v@.2d, v@.2d", a, b)
}
func (h *hybrid) ext(a, b *planned) *planned {
	return h.vec(pipeVector, "ext v@.16b, v@.16b, v@.16b, #8", a, b)
}
func (h *hybrid) up(a *planned, n int) *planned {
	if n < 2 {
		return []func() *planned{func() *planned { return a }, func() *planned { return h.two("add", a, a) }}[n]()
	}
	return h.vec(pipeShift, fmt.Sprintf("shl v@.2d, v@.2d, #%d", n), a)
}

// shift moves the lanes up by counts of their own, or down if these are negative, and addDown is a + (b >> n).
func (h *hybrid) shift(a *planned, first, second int) *planned {
	return h.vec(pipeShift, "ushl v@.2d, v@.2d, v@.2d", a, h.pair(uint64(first), uint64(second)))
}
func (h *hybrid) addDown(a, b *planned, n int) *planned {
	return h.change(pipeShiftAdd, extent{}, fmt.Sprintf("usra v@.2d, v@.2d, #%d", n), a, b)
}

// steady are the constants that stay in v27 to v31.
var steady = [][2]uint64{{mask58, mask58}, {mask58, mask58 >> 1}, {1<<64 - 57, 1<<64 - 58}, {1<<64 - 6, 0}, {1, 0}}

func (h *hybrid) pair(x, y uint64) *planned {
	c := [2]uint64{x, y}
	if k := slices.Index(steady, c); k >= 0 {
		return h.lent(27 + k)
	}
	if !slices.Contains(*h.pool, c) {
		*h.pool = append(*h.pool, c)
	}
	if h.have[c] == nil {
		h.have[c] = &planned{vector: true}
		h.load(fmt.Sprintf("ldr q@, [{pool}, #%d]", 16*slices.Index(*h.pool, c)), []*planned{h.have[c]}, nil)
	}
	return h.have[c]
}

// inFrame gives the address of a place, which lies at most 4 KiB below {mem}, and point writes it. In a plan, all @
// of the two lines are the one result.
func inFrame(r string, at int) string {
	if at >= 4096 {
		return strings.ReplaceAll(fmt.Sprintf("add %s, {mem}, #%d, lsl #12\n\tadd %[1]s, %[1]s, #%[3]d", r, at>>12, at&4095), "@", "%[1]d")
	}
	return fmt.Sprintf("%s %s, {mem}, #%d", map[bool]string{true: "sub", false: "add"}[at < 0], r, max(at, -at))
}

func point(f *file, r string, at int) { f.op("%s", inFrame(r, at)) }

func steps(from, by, n int) (at []int) {
	for k := range n {
		at = append(at, from+by*k)
	}
	return at
}

func wordsAt(at, n int) (places []any) {
	for k := range n {
		places = append(places, at+8*k)
	}
	return places
}

// move loads or stores registers, one or two at a time. x[k] lies at offset[k] from at, which is a place in the frame or
// stands for a register. Pairs of vectors reach 1 KiB.
func (h *hybrid) move(how string, at int, x []*planned, offset []int) {
	base, from, address := h.bases[at], 0, []*planned{}
	if base == "" && h.near != nil {
		base = "near"
	} else if base == "" && at >= 0 && at+offset[len(x)-1] < 1024 {
		base, from = "{mem}", at
	} else if base == "" {
		base, address = "x@", []*planned{h.op(pipeWord, false, extent{}, inFrame("x@", at))}
		address[0].address = true
	}
	for k := 0; k < len(x); k++ {
		n, r, size := 1, "x@", 8
		if x[k].vector {
			r, size = "q@", 16
		}
		text := how + "r " + r
		if k+1 < len(x) && offset[k+1] == offset[k]+size {
			n, text = 2, how+"p "+r+", "+r
		}
		if base != "near" {
			text = fmt.Sprintf("%s, [%s, #%d]", text, base, from+offset[k])
		} else if r, d := h.nearest(at+offset[k], size, n); r != "" {
			text = fmt.Sprintf("%s, [%s, #%d]", text, r, d)
		} else {
			r, d = h.nearest(at+offset[k], size, 1)
			n, text = 1, fmt.Sprintf("%sr %s, [%s, #%d]", how, text[len(text)-2:], r, d)
		}
		if places := wordsAt(at+offset[k], n*size/8); how == "ld" {
			h.load(text, x[k:k+n], places, address...)
		} else {
			h.store(text, places, slices.Concat(x[k:k+n], address)...)
		}
		k += n - 1
	}
}

// nearest is a register from which n values of this size at a place are within reach, and the distance.
func (h *hybrid) nearest(at, size, n int) (string, int) {
	for _, from := range slices.Sorted(maps.Keys(h.near)) {
		if d := at - from; n == 1 && d >= 0 || n == 2 && -64*size <= d && d < 64*size {
			return h.near[from], d
		}
	}
	return "", 0
}

// sum adds small multiples of elements, and a multiple of p that leaves no limb below zero: j·p with the limbs k·2^58 − j,
// k·(2^58 − 1), …, j·2^57 − k. If k = j = 2^e will do, these are the masks, shifted. The ranges include a term that is
// added later.
func (h *hybrid) sum(times []int, x []*fiveVectors, later [9]extent) (y *fiveVectors) {
	y = &fiveVectors{r: later}
	for i := range y.r {
		for n, c := range times {
			require(max(c, -c) < 32, "a coefficient is too large")
			y.r[i] = y.r[i].plus(x[n].r[i].times(between(int64(c), int64(c))))
		}
	}
	var zero [9]uint64
	fits := func(k, j uint64) bool {
		for i := range zero {
			zero[i] = []uint64{k * mask58, k<<58 - j, j<<57 - k}[oneIf(i == 0)+2*oneIf(i == 8)]
			z := new(big.Int).SetUint64(zero[i])
			if r := y.r[i].plus(extent{z, z}); r.lo.Sign() < 0 || r.hi.BitLen() > 64 {
				return false
			}
		}
		return true
	}
	e := slices.IndexFunc([]uint64{0, 1, 2, 4, 8, 16, 32}, func(k uint64) bool { return fits(k, k) }) - 1
	h.times = e
	for kj := uint64(129); e < -1 && (kj%128 == 0 || !fits(kj/128, kj%128)); kj++ {
		require(kj < 64*128, "no multiple of p fits")
	}
	for i, z := range zero {
		y.r[i] = y.r[i].plus(extent{new(big.Int).SetUint64(z), new(big.Int).SetUint64(z)})
	}
	for n := range y.v {
		if c := [2]uint64{zero[limbInLane[2*n]], zero[limbInLane[min(2*n+1, 7)]]}; e > 0 && (h.have[c] == nil || len(x) == 0) {
			y.v[n] = h.up(h.pair(c[0]>>e, c[1]>>e), e)
			h.have[c] = y.v[n]
		} else if e != -1 || len(x) == 0 {
			y.v[n] = h.pair(c[0], c[1])
		}
		for t, c := range times {
			for bit := range 5 {
				if max(c, -c)>>bit&1 == 0 {
					continue
				}
				if part := h.up(x[t].v[n], bit); y.v[n] == nil {
					require(c > 0, "a sum begins with a minus")
					y.v[n] = part
				} else {
					y.v[n] = h.two(map[bool]string{true: "add", false: "sub"}[c > 0], y.v[n], part)
				}
			}
		}
	}
	return y
}

// carry cuts each limb to its width and adds what was cut from the limb below. 2^521 is 1.
func (h *hybrid) carry(x *fiveVectors) (y *fiveVectors) {
	y = &fiveVectors{}
	v := x.v
	below := [5]*planned{h.two("zip1", v[3], v[0]), h.ext(v[3], v[1]), h.two("zip1", v[4], v[2]), h.two("zip2", v[2], v[0]), h.ext(v[1], v[1])}
	for n := range v {
		cut := h.vec(pipeVector, "and v@.16b, v@.16b, v@.16b", v[n], h.pair(mask58, mask58>>oneIf(n == 2)))
		if n == 3 {
			y.v[n] = h.two("add", cut, h.shift(below[n], -57, -58))
		} else {
			y.v[n] = h.addDown(cut, below[n], 58)
		}
	}
	for i := range y.r {
		x.r[i].within(unsigned(64))
		unsigned(bitsOf521(i)).plus(x.r[(i+8)%9].down(bitsOf521((i + 8) % 9))).within(tightLimbs[i])
	}
	y.r = tightLimbs
	return y
}

// A factor in memory has words for right factors and squares, a[i], for squares and left factors, 2a[i], and for left
// factors w[l] = tape(l − 3) + tape(l) + tape(l + 3), where tape(l) is a[l], or 2a[l+9] below zero; all times 8.
type inMemory struct {
	at     int
	offset map[string]int
	r      map[string]extent
	limbs  [9]extent
}

// factorWords lists the words by vectors, and the uses that read each vector: s for squares, l and r for left and right.
var factorWords = [][3]string{{"a1", "a2", "slr"}, {"a4", "a5", "slr"}, {"a7", "a8", "sr"}, {"a0", "a3", "slr"}, {"a6", "d6", "slr"},
	{"d4", "d5", "sl"}, {"d7", "d8", "sl"}, {"d1", "d2", "s"}, {"d0", "d3", "s"}, {"w4", "w5", "l"}, {"w1", "w2", "l"},
	{"w-2", "w-1", "l"}, {"w-5", "w-4", "l"}, {"w0", "w-3", "l"}, {"w3", "", "l"}}

func serves(n int, uses string) bool {
	return slices.ContainsFunc([]byte(uses), func(u byte) bool { return slices.Contains([]byte(factorWords[n][2]), u) })
}

// laidOut is the factor that limbs in these ranges give.
func laidOut(at int, uses string, from int, limbs [9]extent) *inMemory {
	m := &inMemory{at, map[string]int{}, map[string]extent{}, limbs}
	tape := func(l int) extent { return limbs[(l+9)%9].up(3 + oneIf(l < 0)) }
	for i := range 9 {
		limbs[i].within(unsigned(60))
		m.r[fmt.Sprint("a", i)], m.r[fmt.Sprint("d", i)] = tape(i), tape(i-9)
	}
	for l := -5; l <= 5; l++ {
		m.r[fmt.Sprint("w", l)] = tape(l - 3).plus(tape(l)).plus(tape(l + 3))
	}
	for n, words := range factorWords {
		if serves(n, uses) {
			m.offset[words[0]], m.offset[words[1]] = from+16*n, from+16*n+8
		}
	}
	return m
}

func (h *hybrid) write(x *fiveVectors, m *inMemory) {
	var a [5]*planned
	for n := range a {
		a[n] = h.up(x.v[n], 3)
	}
	add, twice := func(a, b *planned) *planned { return h.two("add", a, b) }, h.up(a[4], 1)
	w := []*planned{add(add(a[0], a[1]), a[2])} // each next pair of w has one more pair of limbs doubled
	for _, n := range []int{2, 1, 0} {
		w = append(w, add(w[len(w)-1], a[n]))
	}
	ends := add(h.two("addp", a[3], a[3]), h.two("zip1", twice, a[4])) // w0 and w3; w−3 is w0 + a3
	all := slices.Concat(a[:4], []*planned{h.two("zip1", a[4], twice), h.up(a[1], 1), h.up(a[2], 1), h.up(a[0], 1), h.up(a[3], 1)},
		w, []*planned{h.two("zip1", ends, add(ends, h.ext(a[3], a[3]))), h.ext(ends, ends)})
	if _, more := m.offset["d4"]; !more {
		all[4] = a[4]
	}
	var kept []*planned
	var offsets []int
	for n, v := range all {
		if at, ok := m.offset[factorWords[n][0]]; ok {
			kept, offsets = append(kept, v), append(offsets, at)
		}
	}
	h.move("st", m.at, kept, offsets)
}

// read loads the named words.
func (h *hybrid) read(m *inMemory, names ...string) map[string]*planned {
	slices.SortFunc(names, func(a, b string) int { return m.offset[a] - m.offset[b] })
	names = slices.Compact(names)
	words, x, offsets := map[string]*planned{}, []*planned{}, []int{}
	for _, name := range names {
		at, ok := m.offset[name]
		require(ok, "no word "+name)
		words[name] = &planned{name: name}
		x, offsets = append(x, words[name]), append(offsets, at)
	}
	h.move("ld", m.at, x, offsets)
	for name, x := range words {
		x.extent = m.r[name]
	}
	return words
}

// A wideSum is a column in two words, with or without a sign.
type wideSum struct {
	lo, hi *planned
	r      extent
}

var pipeCarry = pipe{"carry", 2, 2, 2, "word ports"}

func (h *hybrid) term(c *wideSum, signed bool, x, y *planned) {
	word, high, room := unsigned(64), "umulh", unsigned(128)
	if signed {
		word, high, room = unsigned(63).or(unsigned(63).negated()), "smulh", unsigned(127).or(unsigned(127).negated())
	}
	r := x.within(word).times(y.within(word))
	lo := h.op(pipeMul, false, extent{}, "mul x@, x@, x@", x, y).says("@·@", x, y)
	hi := h.op(pipeMul, false, extent{}, high+" x@, x@, x@", x, y).says("@·@", x, y)
	if c.lo != nil {
		sum := []*planned{{}, {}}
		h.add(&instr{text: "adds x%[1]d, x%[3]d, x%[4]d\n\tadc x%[2]d, x%[5]d, x%[6]d", pipe: pipeCarry, out: sum, in: []*planned{c.lo, lo, c.hi, hi}})
		lo, hi, r = sum[0], sum[1], r.plus(c.r)
	}
	*c = wideSum{lo, hi, r.within(room)}
}

// plainColumn holds column c of a·b, which is not negative.
func plainColumn(a, b [9]extent, c int) extent {
	sum := between(0, 0)
	for i := range 9 {
		sum = sum.plus(a[i].times(b[(c-i+9)%9]).up(oneIf(i > c)))
	}
	return sum
}

// opened has the ranges of a product that is not carried. Column c is low + 2^58·high with low in the given range, and
// limb c is low of column c and high of the one below. Column 8 ends at bit 522, so its high part counts twice.
func opened(a, b [9]extent, low extent) (r [9]extent) {
	for i := range r {
		rest := plainColumn(a, b, (i+8)%9).plus(low.negated())
		rest.lo = new(big.Int).Add(rest.lo, big.NewInt(mask58))
		r[i] = low.plus(rest.down(58).up(oneIf(i == 0)))
	}
	return r
}

// product takes 54 products of words, by the blocks of product521: with the thirds X0, X1, X2 of b, A = T(−3)·(X1 − X2),
// B = T(0)·(X2 − X0) and C = T(3)·(X0 − X1), the columns are A − B + W(−3)·X2, C − A + W(0)·X1 and B − C + W(3)·X0.
func (h *hybrid) product(a, b *inMemory, at int) {
	thirds := map[int]map[string]*planned{}
	limb := func(i int) *planned {
		if t := i / 3 * 3; thirds[t] == nil {
			thirds[t] = h.read(b, fmt.Sprint("a", t), fmt.Sprint("a", t+1), fmt.Sprint("a", t+2))
		}
		return thirds[i/3*3][fmt.Sprint("a", i)]
	}
	for _, k := range []int{0, 3, 1, 5, 2, 4} { // A, B, C, then the three of W
		s, name, names, right := 3*(k%3)-3, func(l int) string { return fmt.Sprint("w", l) }, []string{}, [3]*planned{}
		if k < 3 {
			name = func(l int) string { return fmt.Sprintf("%c%d", "ad"[oneIf(l < 0)], (l+9)%9) }
		}
		if k == 2 {
			delete(thirds, 3) // loaded anew
		}
		for y := range right {
			if right[y] = limb(6 - 3*(k%3) + y); k < 3 {
				u, v := limb((3+3*k+y)%9), limb((6+3*k+y)%9)
				right[y] = h.op(pipeWord, false, u.plus(v.negated()), "sub x@, x@, x@", u, v).after("@−@", u, v)
			}
		}
		for l := s - 2; l <= s+2; l++ {
			names = append(names, name(l))
		}
		left, c := h.read(a, names...), [3]wideSum{}
		for y := range 3 {
			for x := range 3 {
				h.term(&c[x], k < 3, left[name(s+x-y)], right[y])
			}
		}
		h.move("st", at, []*planned{c[1].lo, c[2].lo, c[0].hi, c[1].hi, c[0].lo, c[2].hi}, steps(48*k, 8, 6))
	}
}

// blockLows holds the low parts of two blocks less that of a third.
var blockLows = between(-mask58, 2*mask58)

// blocks adds up what product has left. The blocks cancel as integers, so the high parts are those of the plain columns.
func (h *hybrid) blocks(a, b *inMemory, at int) *fiveVectors {
	v := h.vectors(at, 18)
	var inner, outer [3]*planned // limbs 1 and 2 of a third; the low part of its first column and the high of its last
	for g, pair := range [][2]int{{0, 1}, {2, 0}, {1, 2}} {
		three := func(of func(k int) *planned) *planned {
			return h.two("add", h.two("sub", of(pair[0]), of(pair[1])), of(3+g))
		}
		inner[g] = three(func(k int) *planned { return v[3*k+1] })
		outer[g] = three(func(k int) *planned { return v[3*k+2] })
	}
	first := h.two("add", h.two("zip1", outer[0], outer[1]), h.shift(h.two("zip2", outer[2], outer[0]), 1, 0))
	return &fiveVectors{[5]*planned{inner[0], inner[1], inner[2], first, h.two("add", outer[2], h.ext(outer[1], outer[1]))},
		opened(a.limbs, b.limbs, blockLows)}
}

// vectors loads n vectors. Of each three of a product's blocks, the low words are shifted down, and the first is added
// to the second.
func (h *hybrid) vectors(at, n int) (v []*planned) {
	var offsets []int
	for k := range n {
		v, offsets = append(v, &planned{vector: true}), append(offsets, 16*k)
	}
	h.move("ld", at, slices.Clone(v), offsets)
	for k := 0; n == 18 && k < n; k += 3 {
		v[k+1], v[k+2] = h.addDown(v[k+1], v[k], 6), h.shift(v[k+2], -6, 0)
	}
	return v
}

// square takes the 45 products a[i]·a[j] for i ≤ j, twice off the diagonal and twice above 2^522.
func (h *hybrid) square(a *inMemory, at int) {
	var c [9]wideSum
	for _, three := range [][]int{{8, 0, 1}, {2, 3, 4}, {5, 6, 7}} {
		var names []string
		var pairs [][3]int
		name := func(i int, twice bool) string { return fmt.Sprintf("%c%d", "ad"[oneIf(twice)], i) }
		for i := range 9 {
			for _, k := range three {
				if j := (k - i + 9) % 9; i <= j {
					pairs, names = append(pairs, [3]int{i, j, k}), append(names, name(i, i+j >= 9), name(j, i != j))
				}
			}
		}
		words := h.read(a, names...)
		for _, p := range pairs {
			h.term(&c[p[2]], false, words[name(p[0], p[0]+p[1] >= 9)], words[name(p[1], p[0] != p[1])])
		}
	}
	for n := range 5 { // the low words of a vector's limbs, then the high words of those below
		i, j := limbInLane[2*n], limbInLane[min(2*n+1, 8)]
		h.move("st", at, []*planned{c[i].lo, c[j].lo, c[(i+8)%9].hi, c[j-1].hi}, steps(32*n, 8, 4))
	}
}

func (h *hybrid) columns(a *inMemory, at int) *fiveVectors {
	v, y := h.vectors(at, 10), &fiveVectors{r: opened(a.limbs, a.limbs, unsigned(58))}
	v[7] = h.shift(v[7], 1, 0)
	for n := range y.v {
		y.v[n] = h.addDown(v[2*n+1], v[2*n], 6)
	}
	return y
}

// A leaf multiplies in general registers, and beside that finishes an earlier product on NEON. Code that is this short
// stays in the core's cache of decoded instructions. mine and other are m for a product, s for a square, or n for none.
// x0 and x2 point to the factors, x4 to the room for the product, x5 to the earlier one, whose limbs take its place.
// These, shifted up by v26, are added to v0 to v4, and the sum is carried and goes to x6, as five vectors
// and then as a factor for all uses. write checks the ranges of each call.
func leaf(f *file, mine, other byte) {
	const a, b, to, from, out = 1 << 20, 2 << 20, 3 << 20, 4 << 20, 5 << 20
	h := newHybrid(nil)
	h.bases, h.busy = map[int]string{a: "x0", b: "x2", to: "x4", from: "x5", out: "x6"}, []int{2, 4, 5, 6, 30}
	h.idle = []int{1, 3, 27, 29}
	left, right := laidOut(a, "slr", 80, tightLimbs), laidOut(b, "slr", 80, tightLimbs)
	open := h.columns
	if other == 'm' {
		open = func(a *inMemory, at int) *fiveVectors { return h.blocks(a, a, at) }
	}
	if mine == 'm' {
		h.product(left, right, to)
	} else if mine == 's' {
		h.square(left, to)
	}
	words := slices.Clone(h.list)
	x, y := open(left, from), &fiveVectors{r: above(0)}
	h.move("st", from, x.v[:], fiveAt)
	for k := range y.v {
		h.lent(k).ends = true
		y.v[k] = h.two("add", h.lent(k), h.vec(pipeShift, "ushl v@.2d, v@.2d, v@.2d", x.v[k], h.lent(26)))
	}
	y = h.carry(y)
	h.move("st", out, y.v[:], fiveAt)
	h.write(y, laidOut(out, "slr", 80, tightLimbs))
	// The leaf before has just stored what the vectors load, and the next one is about to load what they store.
	if mine != 'n' {
		vectors := slices.Clone(h.list[len(words):])
		for k, s := range vectors {
			if s.pipe == pipeLoad {
				h.apart = append(h.apart, gap{words[0], s, 4 + k})
			} else if s.pipe == pipeStore {
				h.apart = append(h.apart, gap{s, words[len(words)-1], 14})
			}
		}
		h.list = slices.Concat(words[:1], vectors, words[1:])
	}
	f.line("\t.p2align 5\nLleaf521_%c%c:", mine, other)
	timedA64(f, fmt.Sprintf("leaf521%c%c", mine, other), h.plan.write)
	f.op("ret")
}

func newHybrid(pool *[][2]uint64) *hybrid {
	h := &hybrid{plan: &plan{pace: pace{6, 4, 12, 12, 8, 4}, wait: 4, from: combSpills, to: combScalar, outside: map[int]*planned{}}, pool: pool, have: map[[2]uint64]*planned{}}
	for k := range 6 {
		h.lent(26 + k)
	}
	return h
}
