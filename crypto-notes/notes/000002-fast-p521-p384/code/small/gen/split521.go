package main

import (
	"math/big"
	"slices"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A chain of products that wait for each other keeps one element of P-521 across the lanes (chapter 10): nine words at
// the bits 58i, the even and the odd ones below 8 in a vector each, and word 8, of 57 bits, in a general register. A
// product cuts the words into halves of 29 bits. Vectors make the columns 0 to 7 from three products of halves in place of
// four, and MULX makes column 8.
type split [3]*datum
type box [9]extent

const unit58 = 1 << 58

func boxOf(first, odd, even, last *big.Int) (b box) {
	for i, most := range []*big.Int{first, odd, even, odd, even, odd, even, odd, last} {
		b[i] = extent{new(big.Int), most}
	}
	return b
}
func upTo(first, odd, even, last int64) box {
	return boxOf(big.NewInt(first), big.NewInt(odd), big.NewInt(even), big.NewInt(last))
}

// Words are closed as a product leaves them, and carried as carry does. Any words can be carried.
var (
	closed     = upTo(unit58+1<<7, unit58+1<<36, unit58-1, unit58-2)
	carried521 = upTo(unit58+1<<7, unit58+1<<6, unit58+1<<6, unit58/2+1<<6)
	either     = closed.each(func(i int, e extent) extent { return e.or(carried521[i]) })
	word64     = extent{new(big.Int), new(big.Int).SetUint64(1<<64 - 1)}
	fullWords  = boxOf(word64.hi, word64.hi, word64.hi, word64.hi)
)

func (b box) each(f func(i int, e extent) extent) (out box) {
	for i, e := range b {
		out[i] = f(i, e)
	}
	return out
}
func (b box) within(most box) box {
	return b.each(func(i int, e extent) extent { return e.within(most[i]) })
}
func (b box) times(n int64) box {
	return b.each(func(_ int, e extent) extent { return e.times(between(n, n)) })
}

// part has the extents of the even words, the odd words or word 8.
func (b box) part(k int) []extent {
	if k == 2 {
		return b[8:]
	}
	return []extent{b[k], b[k+2], b[k+4], b[k+6]}
}
func (x split) box() (b box) {
	for i := range 8 {
		b[i] = x[i%2].r[i/2]
	}
	b[8] = x[2].r[0]
	return b
}

func extents(a []extent, f func(i int, e extent) extent) (out []extent) {
	for i, e := range a {
		out = append(out, f(i, e))
	}
	return out
}
func plusOf(a, b []extent) []extent {
	return extents(a, func(i int, e extent) extent { return e.plus(b[i]) })
}
func lessOf(a, b []extent) []extent {
	return extents(a, func(i int, e extent) extent { return e.plus(b[i].negated()) })
}
func upOf(a []extent, n int) []extent {
	return extents(a, func(_ int, e extent) extent { return e.up(n) })
}

// downOf stops the generator unless the words hold the whole numbers, which sums before may have wrapped.
func downOf(a []extent, n int) []extent {
	return extents(a, func(_ int, e extent) extent { return e.within(word64).down(n) })
}
func alike4(lo, hi int64) []extent { return slices.Repeat([]extent{between(lo, hi)}, 4) }
func naught(n int) []extent        { return alike4(0, 0)[:n] }

// The columns of a product, by the halves that are multiplied: low·low of the even columns; low·low of the odd ones with
// high·high of the even ones, which has that weight; high·high of the odd ones; the mixed products of the even and of the
// odd columns, of which a square has half; and 64 times column 8. They pass in these registers.
type splitColumns [7]*datum

var columnsIn = []Physical{Y0, Y1, Y3, Y4, Y5, RAX, RCX}

// columnsOf bounds them for a·b, or for a² if other is nil, and stops the generator if a sum of halves leaves 32 bits. Word
// i + j from 9 on comes back twice at i + j − 9, since 2^522 = 2. The words of a square may be negative. product and square
// are not followed instruction by instruction: TestSplitColumns521 runs their text at the ends of the ranges.
func columnsOf(a box, other *box) (c [7][]extent) {
	square, b := other == nil, a
	lo, hi := func(extent) extent { return between(0, mask29) }, func(w extent) extent { return w.down(29) }
	for i, w := range a {
		if square {
			lo(w).plus(hi(w).negated()).up(oneIf(i >= 5)).within(between(-1<<31, 1<<31-1))
			hi(w).up(oneIf(i >= 5)).within(between(-1<<31, 1<<31-1))
		} else {
			b = *other
			lo(w).plus(hi(w)).up(oneIf(i >= 1)).within(between(0, 1<<32-1))
			lo(b[i]).plus(hi(b[i])).within(between(0, 1<<32-1))
		}
	}
	alike := true // f is g
	column := func(k int, f, g func(extent) extent) extent {
		sum := between(0, 0)
		for i := range 9 {
			j := (k - i + 9) % 9
			x := f(a[i]).times(g(b[j]))
			if square && i == j && alike && x.lo.Sign() < 0 {
				x.lo = new(big.Int)
			}
			sum = sum.plus(x.up(oneIf(i > k)))
		}
		return sum
	}
	for l := range 4 {
		for i, e := range []extent{column(2*l, lo, lo), column(2*l+1, lo, lo).plus(column(2*l, hi, hi)), column(2*l+1, hi, hi)} {
			c[i] = append(c[i], e)
		}
		for odd := range 2 {
			alike = false
			mixed := column(2*l+odd, lo, hi)
			if alike = true; !square {
				mixed = mixed.plus(column(2*l+odd, hi, lo))
			}
			c[3+odd] = append(c[3+odd], mixed)
		}
	}
	top := column(8, func(w extent) extent { return w }, func(w extent) extent { return w })
	top.within(extent{between(-1, -1).up(121).lo, between(1, 1).up(122 - oneIf(square)).plus(between(-1, -1)).hi})
	c[5], c[6] = []extent{word64}, []extent{top.down(58)}
	return c
}

// An operand lies around an address, in the form that its use asks for.
//   - asFirst: halves in words of 32 bits, those of word i at firstAt(i) for i from −8 to 7, where i < 0 stands for twice
//     word i + 9; four words in steps of two are one load. Eight times the words, for column 8, from 64, 96 and 48 on.
//   - asSecond: eight times the words from −128, −64 and 40 on, whose upper 32 bits are the high halves; low halves from −96,
//     −32 and 36 on.
//   - asSquared: halves of word i at −64 + 8i for i from −4 to 8; eight times the words from 32 (0 to 3), 96 (4 to 7) and 8
//     on; word 8 at 64.
//
// Loads of high halves take in four bytes behind an operand, on which nothing depends.
const asFirst, asSecond, asSquared = 'f', 's', 'q'

func firstAt(i int) int {
	if i&1 == 1 {
		return -64 + 8*((i+7)/2)
	}
	return -128 + 8*((i+8)/2)
}

var timesEight = map[rune][3]int{asFirst: {64, 96, 48}, asSecond: {-128, -64, 40}}

// A splitter writes arithmetic on such elements. R14 has 57 in its low byte, and R15 is 2^29 − 1.
type splitter struct {
	*block
	cols  splitColumns
	mixed [3]*datum
	shift int // of the mixed products: 29, or 30 after a square
}

func constantRow(x ...uint64) *datum {
	var r []extent
	for _, w := range x {
		n := new(big.Int).SetUint64(w)
		r = append(r, extent{n, n})
	}
	if len(x) == 1 {
		return datumAt(word(x[0]), r...)
	}
	return datumAt(wideWords(x), r...)
}
func fourTimes(x uint64) *datum { return constantRow(x, x, x, x) }

func (s *splitter) reg(x *datum) *datum {
	if x.at == nil {
		return x
	}
	return s.do(map[bool]string{true: "MOVQ", false: "VMOVDQU"}[x.general()], x.r, x)
}

func (s *splitter) add(a, b *datum) *datum {
	if a.at != nil {
		a, b = s.reg(b), a
	}
	switch r := plusOf(a.r, b.r); {
	case !a.general():
		return s.do("VPADDQ", r, b, a)
	case b.at == nil:
		return s.lea(r, a, 1, b)
	default:
		return s.change("ADDQ", r, a, b)
	}
}

func (s *splitter) sub(a, b *datum) *datum {
	if a = s.reg(a); a.general() {
		return s.change("SUBQ", lessOf(a.r, b.r), a, b)
	}
	return s.do("VPSUBQ", lessOf(a.r, b.r), b, a)
}

func (s *splitter) up(a *datum, n int) *datum {
	switch a = s.reg(a); {
	case n == 1:
		return s.add(a, a)
	case !a.general():
		return s.do("VPSLLQ", upOf(a.r, n), imm8(n), a)
	case n <= 3:
		return s.lea(upOf(a.r, n), nil, 1<<n, a)
	}
	return s.change("SHLQ", upOf(a.r, n), a, imm8(n))
}

func (s *splitter) down(a *datum, n int) *datum {
	switch a = s.reg(a); {
	case !a.general():
		return s.do("VPSRLQ", downOf(a.r, n), imm8(n), a)
	case n == 57:
		return s.do("SHRXQ", downOf(a.r, n), R14, a)
	}
	return s.change("SHRQ", downOf(a.r, n), a, imm8(n))
}

func (s *splitter) low58(a *datum) *datum {
	return s.do("VPAND", alike4(0, mask58), fourTimes(mask58), a)
}
func (s *splitter) low57(a *datum) *datum { return s.do("BZHIQ", alike4(0, 1<<57-1)[:1], R14, a) }
func (s *splitter) toVector(a *datum) *datum {
	return s.do("VMOVQ low", slices.Concat(a.r, naught(3)), a)
}
func (s *splitter) toWord(a *datum) *datum { return s.do("VMOVQ", a.r[:1], low{a}) }

// turn moves the lanes up by one and the last to the front. front replaces the first lane of a by that of c.
func (s *splitter) turn(a *datum) *datum {
	return s.do("VPERMQ", slices.Concat(a.r[3:], a.r[:3]), imm8(0x93), a)
}
func (s *splitter) front(a, c *datum) *datum {
	return s.do("VPBLENDD", slices.Concat(c.r[:1], a.r[1:]), imm8(3), c, a)
}

func (x split) each(f func(a *datum) *datum) split { return split{f(x[0]), f(x[1]), f(x[2])} }
func (s *splitter) and(x split, more ...split) split {
	for _, y := range more {
		x = split{s.add(x[0], y[0]), s.add(x[1], y[1]), s.add(x[2], y[2])}
	}
	return x
}
func (s *splitter) less(x split, more ...split) split {
	for _, y := range more {
		x = split{s.sub(x[0], y[0]), s.sub(x[1], y[1]), s.sub(x[2], y[2])}
	}
	return x
}
func (s *splitter) shifted(x split, n int) split {
	if n < 0 {
		return x.each(func(a *datum) *datum { return s.down(a, -n) })
	}
	return x.each(func(a *datum) *datum { return s.up(a, n) })
}
func (s *splitter) thrice(x split) split { return s.and(s.shifted(x, 1), x) }

// nil521 has words of at least those of least, and with extra is 0 modulo p.
func nil521(least box, extra *big.Int) (w [9]uint64) {
	rest := new(big.Int).Set(extra)
	for i, e := range least {
		rest.Add(rest, e.up(58*i).hi)
	}
	p := between(1, 1).up(521).plus(between(-1, -1)).lo
	rest.Mod(rest.Neg(rest), p)
	for i, e := range least {
		w[i] = extent{e.hi, e.hi}.plus(between(0, int64(new(big.Int).Rsh(rest, uint(58*i)).Uint64()&mask58))).within(word64).hi.Uint64()
	}
	return w
}
func constant521(w [9]uint64) split {
	return split{constantRow(w[0], w[2], w[4], w[6]), constantRow(w[1], w[3], w[5], w[7]), constantRow(w[8])}
}

// aboveAll is a multiple of p from which these can be taken word by word.
func aboveAll(list ...box) split { return constant521(nil521(total(list...), new(big.Int))) }
func total(list ...box) (sum box) {
	return list[0].each(func(i int, e extent) extent {
		for _, b := range list[1:] {
			e = e.plus(b[i])
		}
		return e
	})
}

// The vectors cols[2], cols[3] and cols[4] meet no words of the terms. Where columns are taken from terms, close takes these three from cross.
const cross = 17*unit58 + 1<<45

// aboveSquare is a multiple of p, but for what cross adds, from which a² and the others can be taken.
func aboveSquare(a box, list ...box) split {
	c, extra := columnsOf(a, nil), between(0, 0)
	least := total(append(list, upTo(0, 0, 0, unit58))...)
	for i := range 8 {
		least[i] = least[i].plus(c[i%2][i/2])
		extra = extra.plus(between(cross, cross).up(58*i + 30)).plus(between(cross, cross).up(58*i + 58).times(between(int64(i%2), int64(i%2))))
	}
	least[0] = least[0].plus(c[6][0].up(1))
	return constant521(nil521(least, extra.hi))
}

// wide adds products of words to column 8.
func (s *splitter) wide(lo, hi, x, y *datum) (*datum, *datum) {
	l, h := &datum{r: unfollowed(1)}, &datum{r: unfollowed(1)}
	s.act(&act{out: []*datum{l, h}, write: func() {
		s.f.MOVQ(x.op(), RDX)
		s.f.MULXQ(y.op(), l.reg, h.reg)
	}})
	return s.addWide(lo, hi, l, h)
}
func (s *splitter) addWide(lo, hi, x, y *datum) (*datum, *datum) {
	if lo == nil {
		return x, y
	}
	l, h := &datum{r: unfollowed(1)}, &datum{r: unfollowed(1)}
	s.act(&act{in: []*datum{lo, hi, x, y}, out: []*datum{l, h}, onto: 2, write: func() {
		s.f.ADDQ(x.reg, l.reg)
		s.f.ADCQ(y.reg, h.reg)
	}})
	return l, h
}

// wideSigned has a factor y, or x itself.
func (s *splitter) wideSigned(lo, hi, x, y *datum) (*datum, *datum) {
	l, h := &datum{r: unfollowed(1)}, &datum{r: unfollowed(1)}
	a := &act{out: []*datum{l, h}, usesAX: true}
	if lo != nil {
		a.in, a.onto = []*datum{lo, hi}, 2
	}
	a.write = func() {
		s.f.MOVQ(x.op(), RAX)
		s.f.IMULQ(map[bool]Op{true: RAX, false: y.op()}[x == y])
		if lo == nil {
			s.f.MOVQ(RAX, l.reg)
			s.f.MOVQ(RDX, h.reg)
		} else {
			s.f.ADDQ(RAX, l.reg)
			s.f.ADCQ(RDX, h.reg)
		}
	}
	s.act(a)
	return l, h
}

func (s *splitter) finished(shift int, r [7][]extent, c splitColumns) {
	for i := range c {
		c[i].r = r[i]
	}
	s.cols, s.shift = c, shift
}

// loose instructions work on halves; columnsOf has their ranges.
func (s *splitter) loose(name string, operands ...any) *datum {
	return s.do(name, unfollowed(4), operands...)
}
func vectorAt(m Mem, offset int) *datum { return datumAt(m.Offset(offset), unfollowed(4)...) }
func wordAt(m Mem, offset int) *datum   { return datumAt(m.Offset(offset), unfollowed(1)...) }

// product: word j of b meets the words −j, 2 − j, .. of a in the even columns, and those from 1 − j on in the odd ones.
func (s *splitter) product(a, b Mem, boxA, boxB box) {
	var sum [3][2]*datum // of low·low, high·high and (low + high)·(low + high)
	var lo, hi *datum
	window := map[int][3]*datum{}
	for j := range 9 {
		at := timesEight[asSecond][j%2] + 8*(j/2)
		name, l := "VPBROADCASTQ", at+32
		if j == 8 {
			at, name, l = timesEight[asSecond][2], "VPBROADCASTD", 36
		}
		y := [3]*datum{s.loose(name, b.Offset(l)), s.loose("VPBROADCASTD", b.Offset(at+4))}
		y[2] = s.loose("VPADDD", y[0], y[1])
		for _, w := range []int{1 - j, -j} {
			if _, found := window[w]; !found {
				high := s.loose("VMOVDQU", a.Offset(firstAt(w)+4))
				window[w] = [3]*datum{vectorAt(a, firstAt(w)), high, s.loose("VPADDD", a.Offset(firstAt(w)), high)}
			}
			for n := range 3 {
				t, to := s.loose("VPMULUDQ", window[w][n], y[n]), &sum[n][w+j]
				if j > 0 {
					t = s.loose("VPADDQ", t, *to)
				}
				*to = t
			}
		}
		i := 8 - j
		lo, hi = s.wide(lo, hi, wordAt(a, timesEight[asFirst][map[bool]int{true: 2, false: i % 2}[i == 8]]+8*(i%8/2)), wordAt(b, at))
	}
	mixed := func(k int) *datum { return s.loose("VPSUBQ", sum[0][k], s.loose("VPSUBQ", sum[1][k], sum[2][k])) }
	s.finished(29, columnsOf(boxA, &boxB),
		splitColumns{sum[0][0], s.loose("VPADDQ", sum[0][1], sum[1][0]), sum[1][1], mixed(0), mixed(1), lo, hi})
}

// square: column k is twice the sum of a[k/2 + u]·a[(k + 1)/2 − u] over u from 1 to 4, with four k in steps of two side by
// side, and squares: of a[k/2] for even k, and for odd k twice that of a[(k + 9)/2]. Differences stand for sums.
func (s *splitter) square(a Mem, boxA box) {
	var sum [3][2]*datum
	var lo, hi *datum
	halves := func(i, high int) *datum { return s.loose("VMOVDQU", a.Offset(-64+8*i+4*high)) }
	eight := func(i int) *datum { return wordAt(a, map[bool]int{true: 8, false: 32 + 8*i + 32*(i/4)}[i == 8]) }
	times := func(x, y any) *datum { return s.loose("VPMULDQ", x, y) }
	plus := func(x, y *datum) *datum { return s.loose("VPADDQ", x, y) }
	window := map[int][3]*datum{}
	for u := 4; u >= 1; u-- {
		for odd := range 2 {
			for _, w := range []int{u, odd - u} {
				if _, found := window[w]; !found {
					l, h := halves(w, 0), halves(w, 1)
					window[w] = [3]*datum{l, h, s.loose("VPSUBD", h, l)}
				}
			}
			for n := range 3 {
				t, to := times(window[odd-u][n], window[u][n]), &sum[n][odd]
				if u < 4 {
					t = plus(t, *to)
				}
				*to = t
			}
		}
		lo, hi = s.wideSigned(lo, hi, eight(4-u), eight(4+u))
	}
	lo, hi = s.addWide(lo, hi, lo, hi)
	four := eight(4)
	lo, hi = s.wideSigned(lo, hi, four, four)
	l, h, l5, h5 := window[0][0], window[0][1], halves(5, 0), halves(5, 1)
	twice := func(x *datum) *datum { return plus(x, x) }
	mixed := func(k int) *datum { return s.loose("VPSUBQ", sum[2][k], plus(sum[0][k], sum[1][k])) }
	s.finished(30, columnsOf(boxA, nil), splitColumns{plus(twice(sum[0][0]), times(l, l)),
		plus(twice(plus(plus(sum[0][1], times(l5, l5)), sum[1][0])), times(h, h)), twice(plus(sum[1][1], times(h5, h5))),
		plus(mixed(0), times(h, l)), plus(mixed(1), times(a.Offset(-64+8*-4+4), l5)), lo, hi})
}

// An ending says how columns become words. terms are added, or if from is set the columns are taken from them. raise goes
// to the odd words. A fast ending has the shorter path, the other fewer instructions.
type ending struct {
	terms      *split
	from, fast bool
	raise      uint64
}

// close carries odd columns into the even ones above, and these into the odd ones. What leaves word 7 is cut at bit 57
// of word 8, and the upper part goes to word 0.
func (s *splitter) close(e ending) split {
	c, k := s.cols, s.shift
	if e.from {
		x := s.reg(fourTimes(cross))
		c[0], c[1], c[2], c[3], c[4] = s.sub(e.terms[0], c[0]), s.sub(e.terms[1], c[1]), s.sub(x, c[2]), s.sub(x, c[3]), s.sub(x, c[4])
	} else if e.terms != nil {
		c[0], c[1] = s.add(c[0], e.terms[0]), s.add(c[1], e.terms[1])
	}
	out := s.add(s.down(s.add(s.down(c[1], k), c[4]), 58-k), c[2]) // of the odd words
	var top, round *datum                                          // word 8, and what it carries round
	if e.terms == nil {
		top, round = s.addWide(c[5], c[6], c[5], c[6])
		top.r, round.r = c[5].r, plusOf(upOf(c[6].r, 1), alike4(0, 1))
		top = s.down(top, 7)
	} else if top = s.down(c[5], 6); e.from {
		top = s.sub(e.terms[2], top)
		top, round = s.low57(top), s.sub(s.sub(s.down(top, 57), c[6]), c[6])
	} else {
		top = s.add(top, e.terms[2])
		over := s.down(top, 57)
		top, round = s.low57(top), s.lea(plusOf(over.r, upOf(c[6].r, 1)), over, 2, c[6])
	}
	round = s.toVector(round)
	var even, last, late *datum
	if e.fast {
		t := s.do("VINSERTI128", slices.Concat(round.r[:2], out.r[:2]), imm8(1), low{out}, round)
		even = s.add(c[0], s.do("VSHUFPD", slices.Concat(round.r[:1], out.r[:3]), imm8(4), out, t))
		t = s.do("VEXTRACTI128 low", slices.Concat(out.r[2:], naught(2)), imm8(1), out)
		last = s.do("VPSRLDQ low", slices.Concat(out.r[3:], naught(3)), imm8(8), low{t})
		late = s.down(last, 57)
	} else {
		last = s.turn(out)
		even = s.add(s.add(c[0], round), s.do("VPSRLVQ", slices.Concat(downOf(last.r[:1], 57), last.r[1:]), constantRow(57, 0, 0, 0), last))
	}
	top = s.add(top, s.low57(s.toWord(last)))
	if s.mixed[0] != c[3] { // a second ending of the same columns shares these
		s.mixed = [3]*datum{c[3], s.up(c[3], k), s.up(c[4], k)}
	}
	O, E := s.low58(s.add(c[1], s.mixed[2])), s.low58(s.add(even, s.mixed[1]))
	if e.raise != 0 {
		O = s.add(O, fourTimes(e.raise))
	}
	O = s.add(O, s.down(s.add(s.down(even, k), c[3]), 58-k))
	if late != nil {
		E = s.add(E, late)
	}
	return split{E, O, top}
}

// carry takes each word's excess to the next. If oddFirst, the even words end below 2^58.
func (s *splitter) carry(x split, oddFirst bool) split {
	x = x.each(s.reg)
	t := s.turn(s.down(x[1], 58))
	r, top := s.front(t, s.toVector(s.down(x[2], 57))), s.add(s.low57(x[2]), s.toWord(t))
	if oddFirst {
		x[0] = s.add(x[0], r)
		return split{s.low58(x[0]), s.add(s.low58(x[1]), s.down(x[0], 58)), top}
	}
	return split{s.add(s.low58(x[0]), r), s.add(s.low58(x[1]), s.down(x[0], 58)), top}
}

// evens carries the even words alone.
func (s *splitter) evens(x split) split {
	return split{s.low58(x[0]), s.add(x[1], s.down(x[0], 58)), x[2]}
}

// halve: the low bit of a word adds 2^57 to the word below, and that of word 0 adds 2^56 to word 8.
func (s *splitter) halve(x split) split {
	x = x.each(s.reg)
	bit := x.each(func(a *datum) *datum {
		a = s.up(a, 63)
		a.r = alike4(0, 1)[:len(a.r)]
		a.r = upOf(a.r, 63)
		return s.down(a, 6)
	})
	t := s.do("VPERMQ", alike4(0, 1<<57), imm8(0x39), s.front(bit[0], s.toVector(bit[2])))
	return split{s.add(s.down(x[0], 1), bit[1]), s.add(s.down(x[1], 1), t), s.add(s.down(x[2], 1), s.down(s.toWord(bit[0]), 1))}
}

func (s *splitter) put(x *datum, to Mem) {
	s.store(map[bool]string{true: "MOVQ", false: "VMOVDQU"}[x.general()], x, to)
}

// packed has the halves of words side by side, from eight times the words, or also the words.
func (s *splitter) packed(x8, x *datum) *datum {
	if x == nil {
		return s.loose("VPBLENDD", imm8(0xaa), x8, s.loose("VPSRLD", imm8(3), x8))
	}
	return s.loose("VPBLENDD", imm8(0xaa), x8, s.loose("VPAND", fourTimes(mask29), x))
}
func (s *splitter) packedTop(w *datum) *datum {
	high := s.do("ANDNQ", unfollowed(1), w, R15)
	return s.change("SUBQ", unfollowed(1), s.lea(unfollowed(1), w, 8, high), high)
}
func (s *splitter) doubled(x *datum) *datum { return s.loose("VPADDD", x, x) }

// toSquare writes the form asSquared from eight times the words 0 to 3 and 4 to 7, and word 8.
func (s *splitter) toSquare(to Mem, x8 split, below, over *datum) {
	a, b, c := s.packed(x8[0], below), s.packed(x8[1], over), s.packedTop(x8[2])
	s.put(s.doubled(b), to.Offset(-104))
	s.put(a, to.Offset(-64))
	s.put(b, to.Offset(-32))
	s.put(s.up(c, 1), to.Offset(-72))
	s.put(c, to)
	s.put(s.up(x8[2], 3), to.Offset(8))
	s.put(x8[0], to.Offset(32))
	s.put(x8[1], to.Offset(96))
}

// inOrder has the words 0 to 3 and 4 to 7.
func (s *splitter) inOrder(x split) (below, over *datum) {
	a, b, all := s.loose("VPUNPCKLQDQ", x[1], x[0]), s.loose("VPUNPCKHQDQ", x[1], x[0]), x.box()
	return s.do("VINSERTI128", all[:4], imm8(1), low{b}, a), s.do("VPERM2I128", all[4:8], imm8(0x31), b, a)
}

// operand writes 2^n·x in a form, n being 0 but for asSecond. For asSquared it returns what toSquare takes.
func (s *splitter) operand(form rune, x split, n int, to Mem) split {
	x = x.each(s.reg)
	if form == asSquared {
		below, over := s.inOrder(x)
		x8 := split{s.up(below, 3), s.up(over, 3), x[2]}
		s.toSquare(to, x8, below, over)
		return x8
	}
	x8 := s.shifted(x, 3+n)
	if form == asFirst {
		a, b := s.packed(x8[0], x[0]), s.packed(x8[1], x[1])
		s.put(s.doubled(a), to.Offset(firstAt(-7)-8)) // a takes back the first word
		s.put(b, to.Offset(firstAt(1)))
		s.put(a, to.Offset(firstAt(0)))
		s.put(s.doubled(b), to.Offset(firstAt(-8)))
		s.put(s.up(s.packedTop(x[2]), 1), to.Offset(firstAt(-1)))
	}
	for k, at := range timesEight[form] {
		s.put(x8[k], to.Offset(at))
		if form == asFirst {
			continue
		} else if k == 2 {
			s.store("MOVL", low{s.do("RORXL low", unfollowed(1), imm8(3), low{x8[k]})}, to.Offset(36))
		} else if n > 0 {
			s.put(s.loose("VPSRLD", imm8(3), x8[k]), to.Offset(at+32))
		} else {
			s.put(s.loose("VPAND", fourTimes(mask29), x[k]), to.Offset(at+32))
		}
	}
	return x8
}

// leaq has the form without a base, which avo lacks.
func leaq(m Mem, to Register) *ir.Instruction {
	return &ir.Instruction{Opcode: "LEAQ", Operands: []Op{m, to}, Inputs: []Op{m}, Outputs: []Op{to}}
}
