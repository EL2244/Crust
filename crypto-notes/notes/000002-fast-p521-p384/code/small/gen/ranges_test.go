package main

import (
	"math/big"
	"math/bits"
	"os"
	"strings"
	"testing"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
	avo "github.com/mmcloughlin/avo/x86"
)

// Each instruction gives exactly the range of its results on the ends of its operands' ranges.
func TestRangesAreTight(t *testing.T) {
	g := newGraph()
	a := g.arrives(0, ranges{{-9, 5}, {1, 2}, {3, 4}, {5, 6}})
	b := g.arrives(1, ranges{{2, 70}, {7, 8}, {9, 10}, {11, 12}})
	wide := g.arrives(2, same(0, 1<<52-1))
	for name, c := range map[string]struct {
		got  *value
		want ranges
	}{
		"add":      {g.add(a, b), ranges{{-7, 75}, {8, 10}, {12, 14}, {16, 18}}},
		"sub":      {g.sub(a, b), ranges{{-79, 3}, {-7, -5}, {-7, -5}, {-7, -5}}},
		"addIn":    {g.addIn(lane1, b, a, a), ranges{{2, 70}, {2, 4}, {9, 10}, {11, 12}}},
		"subIn":    {g.subIn(lane2, a, b, a), ranges{{-9, 5}, {1, 2}, {5, 7}, {5, 6}}},
		"blend":    {g.blend(lane0|lane3, a, b), ranges{{2, 70}, {1, 2}, {3, 4}, {11, 12}}},
		"shl":      {g.shl(a, 2), ranges{{-36, 20}, {4, 8}, {12, 16}, {20, 24}}},
		"shlEach":  {g.shlEach(a, [4]int64{0, 1, 2, 3}), ranges{{-9, 5}, {2, 4}, {12, 16}, {40, 48}}},
		"shr":      {g.shr(b, 1), ranges{{1, 35}, {3, 4}, {4, 5}, {5, 6}}},
		"sar":      {g.sar(a, 1), ranges{{-5, 2}, {0, 1}, {1, 2}, {2, 3}}},
		"low":      {g.low(a, 3), same(0, 7)},
		"lowUnder": {g.lowUnder(a, 3, g.constant(all(16))), same(16, 23)},
		"mulLow":   {g.mulLow(wide, wide, wide), same(0, 1<<53-2)},
		"mulHigh":  {g.mulHigh(wide, wide, wide), same(0, 1<<53-3)},
		"pick":     {g.pick(a, [4]int64{3, 0, 2, 1}), ranges{{5, 6}, {-9, 5}, {3, 4}, {1, 2}}},
		"gather":   {g.gather(a, b, [4]int64{7, 3, 4, 0}), ranges{{11, 12}, {5, 6}, {2, 70}, {-9, 5}}},
	} {
		if c.got.ranges != c.want {
			t.Error(name, c.got.ranges)
		}
	}
}

type words4 = [4]int64

// run computes the values of a graph, as the processor would, and fails where one leaves its range.
func run(t *testing.T, g *graph, known map[*value]words4) {
	get := func(v *value) words4 {
		if v.loaded() { // a constant
			return words4{v.ranges[0].lo, v.ranges[1].lo, v.ranges[2].lo, v.ranges[3].lo}
		}
		return known[v]
	}
	for _, v := range g.values {
		var old, a, b, out words4
		if n := len(v.in); n > 0 {
			old, a, b = get(v.in[0]), get(v.in[max(n-2, 0)]), get(v.in[n-1])
		}
		for l := range out {
			high, low := bits.Mul64(uint64(a[l])&mask52, uint64(b[l])&mask52)
			switch v.op {
			case "VPXORQ":
			case "VPBLENDMQ":
				out[l] = b[l]
			case "VPADDQ":
				out[l] = a[l] + b[l]
			case "VPSUBQ":
				out[l] = a[l] - b[l]
			case "VPANDQ":
				out[l] = a[l] & b[l]
			case "VPTERNLOGQ":
				out[l] = old[l]&a[l] | b[l]
			case "VPSLLQ":
				out[l] = b[l] << v.imm
			case "VPSRLQ":
				out[l] = int64(uint64(b[l]) >> v.imm)
			case "VPSRAQ":
				out[l] = b[l] >> v.imm
			case "VPSHRDQ":
				out[l] = int64(uint64(a[l])>>v.imm) | b[l]<<(64-v.imm)
			case "VPSHUFB": // as times384 uses it
				out[l] = old[l]&(1<<32-1) | a[l]&(1<<16-1)<<32
			case "VPERMQ":
				out[l] = b[v.imm>>(2*l)&3]
			case "VPMADD52LUQ":
				out[l] = old[l] + int64(low&mask52)
			case "VPMADD52HUQ":
				out[l] = old[l] + int64(high<<12|low>>52)
			default:
				t.Fatal(v.op)
			}
			if v.mask != byteMask && !has(v.mask, l) {
				out[l] = old[l]
			}
			if r := v.ranges[l]; out[l] < r.lo || out[l] > r.hi {
				t.Fatalf("%s: %x is not within %x", v.op, out[l], r)
			}
		}
		known[v] = out
	}
}

// The products are right, and keep to the ranges that they claim, argued ones too, on factors at the ends of theirs.
func TestProducts(t *testing.T) {
	for _, p := range []*ifmaField{ifma384, ifma521} {
		number := func(e element, known map[*value]words4, lane int) *big.Int {
			sum := new(big.Int)
			for i, k := range p.limb {
				sum.Add(sum, new(big.Int).Lsh(big.NewInt(known[e[k]][lane]), uint(p.at[i])))
			}
			return sum.Mod(sum, p.prime)
		}
		for i, o := range append(p.step[:], p.plain, p.twice.first, p.twice.second, p.plain, p.above) {
			g := newGraph()
			a := p.each(func(k int) *value { return g.arrives(k, p.allLoose(k)) })
			b := p.each(func(k int) *value { return g.arrives(k, p.allLoose(k)) })
			factor := p.raised(g, b)
			if i >= 8 && p.squares {
				b, factor = a, a
			}
			c := p.carry(g, p.product(g, a, factor, o), o)
			for range 300 {
				known, most := map[*value]words4{}, noise.Intn(5)
				for _, v := range append(a[:len(a):len(a)], b...) {
					var x words4
					for l := range x {
						if noise.Intn(4) < most {
							x[l] = v.ranges[l].hi
						} else if noise.Intn(2) == 0 {
							x[l] = noise.Int63n(v.ranges[l].hi)
						}
					}
					known[v] = x
				}
				run(t, g, known)
				for l := range 4 {
					want := new(big.Int).Mul(number(a, known, l), number(b, known, l))
					if want.Mod(want, p.prime).Cmp(number(c, known, l)) != 0 {
						t.Fatal(p.name, ": a wrong product")
					}
				}
			}
		}
	}
}

// The argued range of a column of P-521 ends at its start, astray and the high halves of the largest products.
func TestColumns521(t *testing.T) {
	g, p := newGraph(), ifma521
	ones := func(x int64) int64 { return x>>26<<26 - 1 }
	a := p.each(func(k int) *value { return g.arrives(k, same(0, ones(int64(k+20)<<42))) })
	raised := p.raised(g, p.each(func(k int) *value { return g.arrives(k, p.allLoose(k)) }))
	b := p.each(func(k int) *value { r := raised[k].ranges[0]; return g.arrives(k, same(r.lo, ones(r.hi))) })
	for k, column := range times521(g, a, b, lifted) {
		j, sum := below521(k), new(big.Int)
		for i := range 11 {
			sum.Add(sum, new(big.Int).Mul(multiple(1+oneIf(i > j), a[(j-i+11)%11].ranges[0].hi), big.NewInt(b[i].ranges[0].hi)))
		}
		start, shift := start521(lifted, 0, k), 52-width521(j)
		over := column.ranges[0].hi - start - astray - sum.Rsh(sum, 52).Int64()<<shift
		if column.ranges[0].lo != start-astray || over < 0 || over > 11<<shift {
			t.Error(k, over)
		}
	}
}

func TestIntervals(t *testing.T) {
	x, y := interval{-3, 5}, interval{-7, 2}
	if x.plus(y) != (interval{-10, 7}) || x.minus(y) != (interval{-5, 12}) {
		t.Error("sums")
	}
	if !x.holds(x) || x.holds(interval{-4, 5}) || x.holds(interval{-3, 6}) {
		t.Error("holds")
	}
	fr := roundFrame{avx2Field{fresh: x, loose: y}, map[string]int{"a": 0}, map[string]column{"n": {}}}
	if fr.limbs("a+n-a") != (interval{-15, 10}) {
		t.Error("limbs")
	}
}

// The follower takes each instruction as the processor does, and stops at the ends of what fits.
func TestFollower(t *testing.T) {
	a, b := Y8, Y9 // limbs 0 and 1, of which 1 is twice as wide
	shifts, signs, big := Y10, Y11, Y12
	for i, c := range []struct {
		text      func(f *file)
		low, high interval // of Y0, for limbs of a from −3 to 5 and of b from −2 to 7
	}{
		{func(f *file) { f.VMOVDQU(a, Y0) }, interval{-3, 5}, interval{-6, 10}},
		{func(f *file) { f.VMOVSHDUP(b, Y0) }, interval{-4, 14}, interval{-4, 14}},
		{func(f *file) { f.VPSHUFD(U8(0xb1), a, Y0) }, interval{-6, 10}, interval{-3, 5}},
		{func(f *file) { f.VPSHUFD(U8(0xa0), a, Y0) }, interval{-3, 5}, interval{-3, 5}},
		{func(f *file) { f.VPBLENDD(U8(0xaa), a, b, Y0) }, interval{-2, 7}, interval{-6, 10}},
		{func(f *file) { f.VPADDD(a, b, Y0) }, interval{-5, 12}, interval{-10, 24}},
		{func(f *file) { f.VPSUBD(a, b, Y0) }, interval{-7, 10}, interval{-14, 20}},
		{func(f *file) { f.VPADDD(a, b, Y0); f.VPSUBD(a, Y0, Y0) }, interval{-2, 7}, interval{-4, 14}},
		{func(f *file) { f.VPSIGND(signs, a, Y0) }, interval{-5, 3}, interval{-6, 10}},
		{func(f *file) { f.VPSLLD(imm8(1), a, Y0) }, interval{-6, 10}, interval{-12, 20}},
		{func(f *file) { f.VPSLLVD(shifts, a, Y0) }, interval{-12, 20}, interval{-12, 20}},
		{func(f *file) { f.VPSRAD(imm8(1), a, Y0) }, interval{-2, 2}, interval{-3, 5}},
		{func(f *file) { f.VPSRAVD(shifts, a, Y0) }, interval{-1, 1}, interval{-3, 5}},
		{func(f *file) { f.VPAND(shifts, a, Y0) }, interval{0, 2}, interval{0, 1}},
		{func(f *file) { f.VPSRLQ(imm8(32), a, Y0) }, interval{-6, 10}, interval{}},
		{func(f *file) { f.VPXOR(X0, X0, X0) }, interval{}, interval{}},
		{func(f *file) { f.VPXOR(X0, X0, X0); f.VPADDQ(Y0, Y0, Y0); f.VPSLLQ(imm8(32), Y0, Y0) }, interval{}, interval{}},
		{func(f *file) {
			f.VPMULDQ(b, a, Y0)
			f.VPSLLQ(imm8(31), Y0, Y0)
			f.VPADDQ(big, Y0, Y0)
			f.VPSRLQ(imm8(60), Y0, Y0)
		}, interval{14, 15}, interval{}},
		{func(f *file) { f.VPBROADCASTQ(word(1<<33-1), Y0); f.VPSRLQ(imm8(1), Y0, Y0); f.VMOVSHDUP(Y0, Y0) }, interval{}, interval{}},
		{func(f *file) { f.VPMULDQ(a, b, Y0); f.VPADDQ(big, Y0, Y0); f.VPSRLQ(imm8(60), Y0, Y0) }, interval{14, 15}, interval{}},
		{func(f *file) { f.VPMULDQ(b, a, Y0); f.VPSLLQ(imm8(32), Y0, Y0) }, interval{}, interval{-21, 35}},
		{func(f *file) {
			f.VPMULDQ(b, a, Y0)
			f.VPSLLQ(imm8(1), Y0, Y1)
			f.VPSUBQ(Y0, Y1, Y0)
			f.VPSLLQ(imm8(32), Y0, Y0)
		}, interval{}, interval{-21, 35}},
		{func(f *file) { f.VPMULDQ(b, a, Y0); f.VPSLLQ(imm8(61), Y0, Y0); f.VPSRLQ(imm8(62), Y0, Y0) }, interval{0, 3}, interval{}},
	} {
		m := avx2Field{planes: 1, last: 2}.follower(interval{-3, 5}, interval{-2, 7})
		m.follow(func(f *file) {
			f.VMOVDQU(at(0, RSI), a)
			f.VMOVDQU(at(0, RDX), b)
			f.VPBROADCASTQ(word(1<<32|2), shifts)
			f.VPBROADCASTQ(word(7<<32|0xfffffffe), signs)
			f.VPBROADCASTQ(word(15<<60), big)
			c.text(f)
		})
		ends := func(x *quantity) interval {
			r := m.within(x, between(-99, 99), "")
			return interval{r.lo.Int64(), r.hi.Int64()}
		}
		if got := [2]interval{ends(m.read(Y0).low), ends(m.read(Y0).high)}; got != [2]interval{c.low, c.high} {
			t.Error(i, got)
		}
	}
}

// The ranges that the checks start from are those on which tests/field_test.c tries the units, and the room of TWICE
// and STEP is that of c/machine.h.
func TestStatedRanges(t *testing.T) {
	test, _ := os.ReadFile("tests/field_test.c")
	header, _ := os.ReadFile("c/machine.h")
	is := func(r extent, lo, hi int64) bool { return r.lo.Int64() == lo && r.hi.Int64() == hi }
	around := func(r extent, most int64) bool { return is(r, -most, most) }
	for stated, same := range map[string]bool{
		"0, (3 * one_ << 48) - 1);":                      ifma384.loose(0) == span{0, 3<<48 - 1},
		"most_carried = 9 * one_ << 45;":                 ifma384.fresh(0) == span{0, 9 << 45},
		"0, (2 * one_ << width) - 2);":                   ifma521.loose(3) == span{0, 2<<48 - 2},
		"most_carried = (one_ << width) + (1 << 13);":    ifma521.fresh(4) == span{0, 1<<47 + 1<<13},
		"-(1 << 24) - (1 << 18), (1 << 24) + (1 << 18))": avx2384.loose == interval{-1<<24 - 1<<18, 1<<24 + 1<<18},
		"least_carried = -(1 << 10);":                    avx2384.fresh == interval{-1 << 10, avx2384.loose.hi},
		"-(1 << 28) - (1 << 8), (1 << 28) + (1 << 8))":   avx2521.loose == interval{-1<<28 - 1<<8, 1<<28 + 1<<8} && avx2521.fresh == avx2521.loose,
		"58 * k, 0, (one_ << 58) + (1 << 7));":           most521x == 1<<58+1<<7,
		"(k == 17 ? 1 << 27 : 1 << 28) + (1 << 6);":      around(neon521(16), 1<<28+1<<6) && around(neon521(17), 1<<27+1<<6),
		"-(5 * one_ << 46), 5 * one_ << 46);":            around(sve384.loose, 5<<46),
		"most_carried = 17 * one_ << 44;":                is(sve384.fresh, -1<<44, 17<<44),
		"-(one_ << 57) - 128, (one_ << 57) + 128);":      around(sve521.loose, 1<<57+128) && around(sve521.fresh, 1<<57+128),
		"the rest up to d[15] is scratch":                twiceRoom == 16,
		"the rest up to d[27] is scratch":                stepRoom == 28,
	} {
		if !same || !strings.Contains(string(test)+string(header), stated) {
			t.Error(stated)
		}
	}
	if ifma384.slack != [4]int64{0, 9 << 45, 0, 0} { // X as a sum of two products: lazy in field_test.c
		t.Error("slack")
	}
}

// A field or a text that breaks a rule stops the generator, for that reason.
func TestUnitsRefuse(t *testing.T) {
	defer func(kept map[string][]int) { orders = kept }(orders)
	orders = nil // some changes name the registers of the generator's order
	ifma := func(p *ifmaField, change func(q *ifmaField)) func() {
		return func() {
			q := *p
			change(&q)
			q.write(ifmaFile())
		}
	}
	values := func(n int, use func(g *graph, x []*value)) func() {
		return func() {
			g, x := newGraph(), []*value{}
			for i := range n {
				x = append(x, g.shl(g.load(byteAt(i, RDI), same(0, 1)), 1))
			}
			use(g, x)
			g.emit(ifmaFile(), new(maskSet))
		}
	}
	// changed follows the product of v with a change to each instruction. swap changes operand n of those so named.
	changed := func(v avx2Field, change func(i *ir.Instruction)) func() {
		return func() {
			v.follow(v.loose, v.loose, 32, func(f *file) {
				run := f.follow
				f.follow = func(i *ir.Instruction) { change(i); run(i) }
				v.product(f)
			})
		}
	}
	swap := func(name string, n int, old, wrong Op) func(i *ir.Instruction) {
		return func(i *ir.Instruction) {
			if i.Opcode == name && i.Operands[n].Asm() == old.Asm() {
				i.Operands[n] = wrong
			}
		}
	}
	// with521 tries avx2521 with another carry or product. arm widens b behind one of the two ways to load it.
	with521 := func(carry, product func(*file)) func() {
		return func() {
			v := avx2521
			if v.carry, v.product = carry, product; carry != nil {
				v.sum(x86File(), (*file).VPADDD)
			} else {
				v.check(v.loose, v.loose)
			}
		}
	}
	arm := func(load string) func(*file) {
		return func(f *file) {
			run := f.follow
			f.follow = func(i *ir.Instruction) {
				if run(i); i.Opcode == load && i.Operands[0] == Op(plane(RDX, 0)) {
					wider, _ := avo.VPSLLD(imm8(6), Y0, Y0)
					run(wider)
				}
			}
			product521v(f)
		}
	}
	again := func(changed Op) func() { // by put
		return func() { v := avx2521; v.again = func(f *file) { f.VMOVDQU(changed, Y0) }; v.check(v.loose, v.loose) }
	}
	// followed follows text on limbs in Y8 and their product, which may be negative, in Y9.
	followed := func(text func(f *file)) func() {
		return func() {
			avx2Field{planes: 1, last: 1}.follower(interval{-3, 5}, interval{-2, 7}).follow(func(f *file) {
				f.VMOVDQU(at(0, RSI), Y8)
				f.VPMULDQ(at(0, RDX), Y8, Y9)
				text(f)
			})
		}
	}
	biased := func(bias int64) func() { return func() { avx2521.biased(0, uint64(bias)) } }
	// rowOf checks row 0 of a product of P-521, made by the book and then changed.
	rowOf := func(change func(g *graph, a, b element, s *row)) func() {
		return func() {
			g := newGraph()
			limbs := func() element { return ifma521.each(func(k int) *value { return g.arrives(nothing, same(0, 9)) }) }
			a, b, s := limbs(), limbs(), row{g.constant(all(5)), g.zero()}
			for j := range b {
				x := a[0]
				if j > 0 {
					x = g.add(a[11-j], a[11-j])
				}
				s = row{g.mulLow(s.low, x, b[j]), g.mulHigh(s.high, x, b[j])}
			}
			if low, high, left := s.check(0, a, b); low != all(5) || high != all(0) || left != 11 {
				t.Error("a row by the book")
			}
			change(g, a, b, &s)
			s.check(0, a, b)
		}
	}
	for _, c := range []struct {
		why   string
		wrong func()
	}{
		{"52 bits", func() { g := newGraph(); g.mulLow(g.zero(), g.zero(), g.constant(all(1<<52))) }},
		{"never used", values(1, func(*graph, []*value) {})},
		{"left in one register", values(2, func(g *graph, x []*value) { g.leave(x[0], 3); g.leave(x[1], 3) })},
		{"too many masks", values(1, func(g *graph, x []*value) {
			for mask := range 8 {
				g.store(g.addIn(mask, x[0], x[0], x[0]), at(0, RSI))
			}
		})},
		{"the scratch is too small", values(33+(fieldAt-scratchAt)/32, func(g *graph, x []*value) {
			for _, v := range x {
				g.store(v, at(0, RSI))
			}
		})},
		{"not loose", ifma(ifma384, func(q *ifmaField) { q.negation = limbs384(1, 0) })},
		{"not loose", ifma(ifma384, func(q *ifmaField) { q.negation = limbs384(4, 3) })},
		{"not loose", ifma(ifma384, func(q *ifmaField) { q.slack[3] = 15 << 45 })},
		{"4p", ifma(ifma384, func(q *ifmaField) { q.loose = func(int) span { return span{0, 4 << 48} } })},
		{"needs a mask", ifma(ifma384, func(q *ifmaField) { q.masks = nil })},
		{"a mask is not set", ifma(ifma521, func(q *ifmaField) {
			q.carrySum = func(g *graph, c element) element {
				c = ifma521.carrySum(g, c)
				c[0] = g.blend(lane1, c[0], c[0])
				return c
			}
		})},
		{"not within", ifma(ifma384, func(q *ifmaField) { q.slack = all(0) })},
		{"not within", ifma(ifma384, func(q *ifmaField) { q.step[3] = raised384(1, 0, 0, 0) })},
		{"not within", ifma(ifma384, func(q *ifmaField) { q.plain = raised384(1, 1, 1, 1) })},
		{"not within", ifma(ifma384, func(q *ifmaField) { q.twice.second = raised384(0, 0, 0, 5) })},
		{"not within", ifma(ifma384, func(q *ifmaField) { q.twice.enter = func(_ *graph, x element, _ [4]int) element { return x } })},
		{"multiple of 32", ifma(ifma521, func(q *ifmaField) { q.plain.lift = all(513) })},
		{"depends on its caller", ifma(ifma521, func(q *ifmaField) {
			q.product = func(g *graph, a, b element, o offsets) element {
				if o != lifted {
					g.low(a[0], 3)
				}
				return times521(g, a, b, o)
			}
		})},
		{"lanes differ", ifma(ifma521, func(q *ifmaField) { q.plain.lift[0] += 32 })},
		{"scratch", func() { vec32((fieldAt - scratchAt) / 32) }},
		{"factor leaves 32 bits", func() { avx2384.check(interval{0, 1 << 30}, interval{0, 1}) }},
		{"factor leaves 32 bits", func() { avx2384.check(interval{0, 1}, interval{-1 << 30, 0}) }},
		{"factor leaves 32 bits", func() { avx2521.check(interval{-1 << 29, 1 << 29}, interval{0, 1}) }},
		{"factor leaves 32 bits", func() { avx2521.check(interval{0, 1}, interval{-1<<31/6 - 1, 1<<31/6 + 1}) }},
		{"column leaves 64 bits", func() { avx2384.check(interval{-1<<26 - 1, 0}, interval{0, 1 << 25}) }},
		{"factor leaves 32 bits", func() {
			avx2521.follow(interval{-1 << 29, 1 << 29}, interval{}, 1, func(f *file) { square521v(f); columns521v(f) })
		}},
		{"limb 0 is not fresh", func() { v := avx2521; v.fresh.hi = centre29 + 1; v.check(v.loose, v.loose) }},
		{"limb 1 is not fresh", func() { v := avx2384; v.fresh.lo = -511; v.sum(x86File(), (*file).VPSUBD) }},
		{"not within", func() { v := avx2521; v.loose.lo = -mask29; v.get(v, x86File()) }},
		{"4p", func() { v := avx2384; v.loose.hi = 2 << 24; v.get(v, x86File()) }},
		{"7·2^521", func() { v := avx2521; v.loose.hi = 5 << 28; v.get(v, x86File()) }},
		{"not loose", func() { v := avx2521; v.loose.hi++; v.check(v.loose, v.loose) }},
		{"not loose", func() { v := avx2521; v.loose.lo = 0; v.check(v.loose, v.loose) }},
		{"limb leaves 32 bits", func() { v := avx2521; v.loose.hi = 1 << 30; v.sum(x86File(), (*file).VPADDD) }},
		{"column leaves 64 bits", changed(avx2521, swap("VPBROADCASTQ", 0, word(start521v), word(start521v/64)))},
		{"column leaves 64 bits", changed(avx2384, swap("VPBROADCASTQ", 0, word(cutStart), word(cutStart/8)))},
		{"before it is written", changed(avx2521, swap("VMOVDQU", 1, vec32(0), vec32(3)))},
		{"not followed", changed(avx2384, func(i *ir.Instruction) { i.Opcode = strings.Replace(i.Opcode, "VPSUBQ", "VPORQ", 1) })},
		{"not a constant", changed(avx2384, swap("VPMULDQ", 0, Y4, Y1))},
		{"not limbs of a", func() { bilinear(known(1), known(0)) }},
		{"not a constant", changed(avx2384, swap("VPAND", 0, Y15, Y9))},
		{"is not fresh", with521(func(f *file) { f.JMP(f.to("over")); carry521v(f); f.label("over") }, nil)},
		{"a jump out", with521(func(f *file) { carry521v(f); f.JMP(f.to("four")) }, nil)},
		{"not followed: JNE", with521(func(f *file) { f.TESTQ(RBX, RBX); f.JNE(f.to("four")) }, nil)},
		{"not followed: JEQ", with521(func(f *file) { f.JEQ(f.to("four")) }, nil)},
		{"a part of a vector: X0", with521(func(f *file) { carry521v(f); f.VMOVDQU(at(0, RSI), X0) }, nil)},
		{"a part of a vector", with521(func(f *file) { carry521v(f); f.VMOVDQU(Y0, vec32(0).Offset(8)) }, nil)},
		{"a part of a vector", with521(func(f *file) { carry521v(f); f.VPAND(word(1), Y0, Y0) }, nil)},
		{"not a constant", with521(nil, func(f *file) { product521v(f); f.VMOVDQU(Y0, vec32(0)) })}, // seen by the next turn of MULBY
		{"factor leaves 32 bits", with521(nil, arm("VMOVDQU"))},
		{"factor leaves 32 bits", with521(nil, arm("VPBROADCASTQ"))},
		{"elements behind d", func() { avx2384.rounds(x86File(), twiceRounds, twiceRoom-1, nil) }},
		{"elements behind d", func() { ifma384.newLoop(x86File(), RDI, twiceRoom).address(4, 0, 0) }},
		{"elements behind d", func() { ifma384.newLoop(x86File(), RDI, twiceRoom-1).address(3, 0, 0) }},
		{"<nil>", func() { ifma384.newLoop(x86File(), RDI, twiceRoom).address(3, 0, 0) }},
		{"a carried factor", func() {
			avx2521.rounds(x86File(), []round{{"a b c d", "a+a+a+a+a+a+a b c d", "b b c d"}}, twiceRoom, nil)
		}},
		{"a carried factor", func() {
			avx2521.rounds(x86File(), []round{{"a b c d", "b b c d", "a+a+a+a+a+a+a b c d"}}, twiceRoom, nil)
		}},
		{"leave a rest", func() { defer func(old int) { fieldAt = old }(fieldAt); fieldAt += 63; leave(x86File()) }},
		{"<nil>", func() { imm8(255) }},
		{"<nil>", followed(func(f *file) { f.VPBROADCASTQ(word(1<<31-1), Y0); f.VPSRAD(imm8(0), Y0, Y0) })},
		{"factor leaves 32 bits", func() { v := avx2521; v.again, v.product = nil, arm("VPBROADCASTQ"); v.check(v.loose, v.loose) }},
		{"before it is written: Y11", again(Y11)},
		{"before it is written: Y12", again(Y12)},
		{"followed for avx2384mul", func() {
			v, f := avx2384, x86File()
			v.product = func(g *file) { require(g == f, "followed for "+f.unit) }
			v.write(f)
		}},
		{"the second pass", func() { v := avx2384; v.planes = 7; v.scan(x86File()) }},
		{"squares alone", func() { avx2384.rounds(x86File(), []round{{"a b c d", "a b c d", "a b c d"}}, twiceRoom, nil) }},
		{"not followed: TESTQ", followed(func(f *file) { f.TESTQ(RBX, RAX) })},
		{"not followed: TESTQ", followed(func(f *file) { f.TESTQ(RAX, RBX) })},
		{"<nil>", func() {
			m := avx2Field{planes: 1, last: 1}.follower(interval{2, 5}, interval{3, 7})
			m.within(m.read(at(0, RSI)).low, between(2, 5), "a")
			m.within(m.read(at(0, RDX)).low, between(3, 7), "b")
		}},
		{"not followed: CALL", followed(func(f *file) { f.CALL(unitAt("reduce")) })},
		{"not followed: JEQ", followed(func(f *file) { f.TESTQ(RBX, RBX); f.CALL(unitAt("put")); f.JEQ(f.to("x")); f.label("x") })},
		{"a part of a vector", followed(func(f *file) { f.VMOVDQU(Y8, viaR8(0)) })},
		{"four lanes only", values(2, func(g *graph, x []*value) { lanes = 8; g.store(g.subIn(7, x[0], x[1], x[0]), at(0, RSI)) })},
		{"four lanes only", values(2, func(g *graph, x []*value) { lanes = 8; g.store(g.gather(x[0], x[1], all(4)), at(0, RSI)) })},
		{"a multiple of four", func() { wideWords([]uint64{1, 2}) }},
		{"not followed: ADDQ", followed(func(f *file) { f.ADDQ(RAX, RSI) })},
		{"range: VPBLENDD", followed(func(f *file) { f.VPBLENDD(U8(0x55), Y8, Y8, Y0) })},
		{"range: VPAND", followed(func(f *file) { f.VPBROADCASTQ(word(1<<32-1), Y0); f.VPAND(Y0, Y8, Y0) })},
		{"<nil>", followed(func(f *file) { f.VPBROADCASTQ(word(0), Y0); f.VPAND(Y0, Y8, Y0) })},
		{"not followed", followed(func(f *file) { f.VPXOR(Y8, Y9, Y0) })},
		{"limb leaves 32 bits", followed(func(f *file) { f.VPSRAD(imm8(1), Y9, Y0) })},
		{"limb leaves 32 bits", followed(func(f *file) {
			f.VPBROADCASTQ(word(1<<33), Y0)
			f.VPSRLQ(imm8(1), Y0, Y0)
			f.VMOVSHDUP(Y0, Y0)
			f.VPSRAD(imm8(0), Y0, Y0)
		})},
		{"column leaves 64 bits", followed(func(f *file) { f.VPADDQ(Y8, Y9, Y0); f.VPSRLQ(imm8(1), Y0, Y0) })},
		{"column leaves 64 bits", followed(func(f *file) { f.VPADDQ(Y9, Y8, Y0); f.VPSRLQ(imm8(1), Y0, Y0) })},
		{"column leaves 64 bits", followed(func(f *file) { f.VPSRLQ(imm8(32), Y9, Y0) })},
		{"column leaves 64 bits", followed(func(f *file) { f.VPSRLQ(imm8(31), Y8, Y0) })},
		{"not within", biased(unit521 - 1)},
		{"<nil>", biased(unit521)},
		{"<nil>", biased(1<<32 - 1 - unit521)},
		{"not within", biased(1<<32 - unit521)},
		{"halves of a row differ", rowOf(func(g *graph, a, b element, s *row) { s.low = g.mulLow(s.low, a[0], b[0]) })},
		{"do not add up to a row", rowOf(func(g *graph, a, b element, s *row) {
			*s = row{g.mulLow(s.low, a[0], b[0]), g.mulHigh(s.high, a[0], b[0])}
		})},
		{"<nil>", rowOf(func(g *graph, a, b element, s *row) { // a product that is taken off counts too
			x := g.add(a[1], a[2])
			s.low = g.sub(g.mulLow(g.mulLow(s.low, a[1], b[0]), a[2], b[0]), g.mulLow(g.zero(), x, b[0]))
			s.high = g.sub(g.mulHigh(g.mulHigh(s.high, a[1], b[0]), a[2], b[0]), g.mulHigh(g.zero(), x, b[0]))
			_, _, left := s.check(0, a, b)
			require(left == 14, "products left")
		})},
		{"more than products", rowOf(func(g *graph, a, b element, s *row) { s.high = g.add(s.high, a[0]) })},
		{"the bias", func() { carriable(big.NewInt(leastBias+1), big.NewInt(0), "") }},
		{"the sum", func() { carriable(big.NewInt(0), multiple(2, 1<<63-mostBias/2), "") }},
		{"no name", func() { roundFrame{}.limbs("a") }},
	} {
		refuses(t, c.why, c.wrong)
		lanes = 4
	}
	vec32((fieldAt-scratchAt)/32 - 1)
	carriable(big.NewInt(leastBias), multiple(2, 1<<63-mostBias/2-1), "")
}
