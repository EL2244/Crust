package main

import (
	"fmt"
	"slices"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The routines for P-521 end in a chain on one point, so an element lies across the lanes (chapter 10). A row has three
// vectors: limb k is word 10 − k, and word 11 is a pad on which no limb depends. The limb above in the order of bits
// lies four words on, and for the words 7 to 10 among the first four.
type limbRow [3]*value

type rows struct {
	*graph
	placed int      // the instructions before this one have their time
	slack  int      // see during
	when   [][2]int // see next
}

// The rows lie side by side from d[16] on: the state, two more, and the limbs of the point that is added, in every
// second word. The state stands for x = X/Z², 2y = N/Z³, with U·V − F + N² = 3X² + a·Z⁴. N and U stay in Y0 to Y5.
const rowX, rowN, rowZ, rowU, rowV, rowF, rowT = 0, 1, 2, 3, 4, 5, 6

func rowAt(i, word int) Mem { return at(16+12*i+word, R9) }
func pointAt(h, k int) Mem  { return at(112+22*h+2*k, R9) }

// addend521 is the range of limb k of x (h = 0) and of n.
func addend521(h, k int) span { return span{0, int64(1+h)<<width521(k) + 1<<15} }

// stateMost bounds limb k of row i, in units with some slack, and F in bits.
func stateMost(i, k int) int64 {
	if i == rowF {
		return 1 << 60
	}
	return []int64{2, 1, 1, 3, 5}[i] * (1<<width521(k) + 1<<16)
}

func stateRanges(i, v int) (r ranges) {
	for l := range r {
		if k := 10 - 4*v - l; k >= 0 {
			r[l].hi = stateMost(i, k)
		} else {
			r[l] = pad
		}
	}
	return r
}

// padded marks the pad.
func padded(r limbRow) limbRow {
	r[2].ranges[3] = pad
	return r
}

func (g *rows) each(op func(a, b *value) *value, a, b limbRow) limbRow {
	return padded(limbRow{op(a[0], b[0]), op(a[1], b[1]), op(a[2], b[2])})
}
func (g *rows) and(a, b limbRow) limbRow  { return g.each(g.add, a, b) }
func (g *rows) less(a, b limbRow) limbRow { return g.each(g.sub, a, b) }

// shifted is a·2^n.
func (g *rows) shifted(a limbRow, n int) limbRow {
	return g.each(func(a, _ *value) *value { return g.shl(a, n) }, a, a)
}

// primes is n·p.
func (g *rows) primes(n int64) (r limbRow) {
	for v := range r {
		var x [4]int64
		for l := range x {
			x[l] = multiple521(n)[max(10-4*v-l, 0)]
		}
		r[v] = g.constant(x).as("%d·p", n)
	}
	return r
}

// align takes four words from word n on of lo and, behind it, hi.
func (g *rows) align(n int, lo, hi *value) *value {
	v := g.op("VALIGNQ", n, allLanes, nil, hi, lo, unknown)
	for l := range 4 {
		v.ranges[l] = []*value{lo, hi}[(l+n)/4].ranges[(l+n)%4]
	}
	return v
}

// window has the words s to s + 3 of a, followed by 2a.
func (g *rows) window(a limbRow, s int) *value {
	switch {
	case s >= 11:
		return g.add(g.window(a, s-11), g.window(a, s-11))
	case s > 7:
		return g.align(s-7, g.window(a, 7), g.window(a, 11))
	case s%4 != 0:
		return g.align(s%4, a[s/4], a[s/4+1])
	}
	return a[s/4]
}

// up moves words to the limbs above.
func (g *rows) up(a limbRow, shift func(x *value, width int) *value) limbRow {
	return limbRow{shift(g.align(3, a[1], a[2]), 48), shift(a[0], 47), shift(a[1], 47)}
}

func (g *rows) carry(a limbRow) (low limbRow) {
	for v, ones := range g.primes(1) {
		low[v] = g.op("VPANDQ", nothing, allLanes, nil, a[v], ones, func(_, b span) span { return span{0, b.hi} })
	}
	return g.and(low, g.up(a, g.shr))
}

// mul returns the columns of a·b on top of start: vector v is the sum over j of window 4v + j of a times limb j of b.
// Windows from 11 on are twice others, so their sum is made first and doubled. If split, each sum is two chains.
func (g *rows) mul(a limbRow, b func(j int) *value, start limbRow, split bool) limbRow {
	var sum [2][2]limbRow // low and high halves, in two chains
	for i := range 33 {
		w, v := i/3, i%3
		if split { // so that the chains take turns
			w = []int{0, 8, 1, 9, 2, 10, 3, 4, 5, 6, 7}[w]
		}
		j := (w - 4*v + 11) % 11
		for h, multiply := range []func(sum, x, y *value) *value{g.mulLow, g.mulHigh} {
			c := oneIf((split || h == 0 && start[v] != nil) && (4*v+j >= 11 || v == 0 && i%2 == 1 && split))
			x := &sum[h][c][v]
			if *x == nil && h == 0 && c == 0 {
				*x = start[v]
			}
			if *x == nil {
				*x = g.zero()
			}
			if *x = multiply(*x, g.window(a, w), b(j)); j == 10 && v > 0 {
				*x = g.add(*x, *x)
			}
		}
	}
	for h := range sum {
		for v, x := range sum[h][1] {
			if x != nil {
				sum[h][0][v] = g.add(sum[h][0][v], x)
			}
		}
	}
	return g.and(sum[0][0], g.up(sum[1][0], func(x *value, width int) *value { return g.shl(x, 52-width) }))
}

// sqr returns the columns of a² from 18 products of two windows. Lane by lane these are the columns 3 1 10 8, 6 4 2 0
// and 9 7 5 3, of which 1 and the last four come out as halves. Six permutations bring them to their limbs.
func (g *rows) sqr(a limbRow) (c limbRow) {
	var low, high [3]*value
	pairs := [][]int{{3, 3, 7, 10, 8, 9, 11, 6, 12, 5, 13, 4}, {4, 10, 11, 3, 6, 8, 5, 9, 12, 2, 7, 7}, {0, 0, 7, 4, 8, 3, 6, 5, 10, 1, 9, 2}}
	for i := range 6 {
		for v, w := range pairs {
			if i == 0 {
				low[v], high[v] = g.zero(), g.zero()
			} else if i == 5 && v == 1 {
				low[v], high[v] = g.add(low[v], low[v]), g.add(high[v], high[v])
			}
			x, y := g.window(a, w[2*i]), g.window(a, w[2*i+1])
			low[v], high[v] = g.mulLow(low[v], x, y), g.mulHigh(high[v], x, y)
		}
	}
	low[0], low[2] = g.addIn(lane1, low[0], low[0], low[0]), g.add(low[2], low[2])
	even, odd := [4]int64{0, 6, 1, 7}, [4]int64{2, 4, 3, 5}
	c[0] = g.add(g.gather(low[0], low[2], odd), g.shlEach(g.gather(high[0], high[1], even), [4]int64{5, 4, 5, 4}))
	c[1] = g.add(g.gather(low[1], low[2], even), g.shlEach(g.gather(high[0], high[2], odd), [4]int64{5, 6, 5, 6}))
	c[2] = g.add(g.gather(low[1], low[0], [4]int64{2, 5, 3, 0}), g.shlEach(g.gather(high[1], high[2], even), [4]int64{5, 6, 5, 6}))
	return padded(c)
}

// state reads the rows. N arrives in registers and lies in memory too.
func (g *rows) state() (s [6]limbRow) {
	for i := range s {
		for v := range 3 {
			if i == rowN || i == rowU {
				s[i][v] = g.arrives(v+3*oneIf(i == rowU), stateRanges(i, v))
			} else {
				s[i][v] = g.load(rowAt(i, 4*v), stateRanges(i, v))
			}
		}
	}
	return s
}

// put stores row i of the state, and hand leaves N and U in their registers.
func (g *rows) put(i int, r limbRow) {
	within(r[:], func(v int) ranges { return stateRanges(i, v) })
	g.spread(i, r)
}
func (g *rows) hand(n, u limbRow) {
	within(u[:], func(v int) ranges { return stateRanges(rowU, v) })
	g.during(1000, 1000)
	for v := range 3 {
		g.leave(n[v], v)
		g.leave(u[v], 3+v)
	}
	g.during(1000, 1000)
}

// limbs reads limb j of r, which lies in row i, into all lanes; spread stores r there first.
func (g *rows) limbs(i int, r limbRow) func(j int) *value {
	return func(j int) *value { return g.graph.spread(rowAt(i, 10-j), natural(r[(10-j)/4].ranges[(10-j)%4])) }
}
func (g *rows) spread(i int, r limbRow) func(j int) *value {
	for v, x := range r {
		g.store(x, rowAt(i, 4*v))
	}
	return g.limbs(i, r)
}

// during spreads the products written since the last call over the cycles from to to, and puts what follows them
// behind. flush writes the graph in the order of these times. The numbers bear on speed alone.
func (g *rows) during(from, to int) {
	multiplies := func(v *value) bool { return v.op[2] == 'M' }
	list, i := g.values[g.placed:], 0
	n := len(slices.DeleteFunc(slices.Clone(list), func(v *value) bool { return !multiplies(v) }))
	for _, v := range list {
		if v.time = from + (to-from)*i/max(n, 1); multiplies(v) {
			i++
		} else if i == n {
			v.time, v.early = to+g.slack, true
			for _, x := range v.in {
				if x.early {
					v.time = max(v.time, x.time+1+2*oneIf(x.op == "VALIGNQ" || x.op == "VPERMT2Q"))
				}
			}
		}
	}
	g.placed = len(g.values)
}

// next takes the first cycle and the number of cycles from the list when.
func (g *rows) next() {
	g.during(g.when[0][0], g.when[0][0]+g.when[0][1])
	g.when = g.when[1:]
}

func (g *rows) flush(f *file, m *maskSet) {
	before, seen := g.needs(), map[*value]bool{}
	var list []*value
	var visit func(v *value)
	visit = func(v *value) {
		if !seen[v] {
			seen[v] = true
			for _, x := range before[v] {
				visit(x)
			}
			list = append(list, v)
		}
	}
	for _, v := range slices.SortedStableFunc(slices.Values(g.values), func(a, b *value) int { return a.time - b.time }) {
		if v.op[2] == 'M' || v.op[0] != 'V' || v.early {
			visit(v)
		}
	}
	require(len(list) == len(g.values), "a value is not used")
	g.values, g.placed = list, 0
	g.emit(f, m)
}

// The steps of the chain. They place, carry and time their values by hand, and TestRows521 holds the values to these lines.
// doubleRows521 takes the state to minus its double (catalogue, dbl-tangent-uvf-4m3s), and addRows521 adds the point
// (x, n) (madd-tangent-neg-7m4s, with the sign of Z turned). If h = 0, Z becomes zero.
const doubleRows521 = `
	g = N*N; L = U*V - F + g
	b := g*X
	D = L*L - 3*b
	B = b; X ~ D + B; F := L*D
	Z = N*Z
	N = g*g + 2*F
	U ~ D + N; V ~ D + L - N`
const addRows521 = `
	zz = Z*Z; zn = Z*n
	h = x*zz - X; r = zn*zz - N
	hh = h*h
	Z = (Z - h)*(Z - h) - zz - hh
	j := hh*(4*h); J = j; w := hh*(4*X)
	E = r*r - j - 3*w
	W = w; X ~ E + W; F := E*(J - r)
	N = 2*J*(N + E) - 2*F
	U ~ E - N; V ~ E - r + N`

// double stores nothing before an addition (last), and returns X, N and Z.
func (g *rows) double(last bool) (X, N, Z limbRow) {
	s := g.state()
	gg := g.carry(g.sqr(s[rowN]))
	g.next()
	L := g.carry(g.and(g.mul(s[rowU], g.limbs(rowV, s[rowV]), g.less(g.primes(1<<13+1), s[rowF]), false), gg))
	g.next()
	b := g.mul(gg, g.limbs(rowX, s[rowX]), limbRow{}, false)
	rest := g.less(g.less(g.primes(1<<14), b), g.and(b, b))
	g.next()
	limbsL := g.spread(rowT, L)
	D := g.carry(g.and(g.sqr(L), rest))
	g.next()
	g4 := g.sqr(gg)
	X = g.and(D, g.carry(b))
	nextZ := func() limbRow { return g.carry(g.mul(s[rowN], g.limbs(rowZ, s[rowZ]), limbRow{}, false)) }
	if last {
		g.next()
		Z = nextZ()
		g.next()
		M := g.mul(D, limbsL, limbRow{}, false)
		N = g.carry(g.and(g.and(g4, M), M))
		g.next()
		return X, N, Z
	}
	g.put(rowX, X)
	DL := g.and(g.and(D, g.primes(2)), L)
	g.next()
	M := g.mul(D, limbsL, limbRow{}, false)
	N = g.carry(g.and(g.and(g4, M), M))
	g.put(rowV, g.less(DL, N))
	U := g.and(D, N)
	g.put(rowN, N)
	g.put(rowF, M)
	g.next()
	g.put(rowZ, nextZ())
	g.next()
	g.hand(N, U)
	return
}

// addition follows a doubling.
func (g *rows) addition(X, N, Z limbRow, x, n func(int) *value) {
	X4 := g.spread(rowU, g.shifted(X, 2))
	zz := g.carry(g.sqr(Z))
	g.next()
	zn := g.spread(rowV, g.carry(g.mul(Z, n, limbRow{}, false)))
	g.next()
	minusX := g.less(g.primes(3), X)
	h := g.carry(g.and(g.mul(zz, x, limbRow{}, false), minusX))
	h4 := g.spread(rowF, g.shifted(h, 2))
	g.next()
	r := g.carry(g.mul(zz, zn, g.less(g.primes(2), N), false))
	g.next()
	hh := g.carry(g.sqr(h))
	g.next()
	zh := g.sqr(g.less(g.and(Z, g.primes(2)), h))
	g.put(rowZ, g.carry(g.and(zh, g.less(g.less(g.primes(3), zz), hh))))
	g.next()
	j := g.mul(hh, h4, limbRow{}, false)
	J := g.carry(j)
	Jr := g.spread(rowT, g.less(g.and(J, g.primes(2)), r))
	g.next()
	W := g.mul(hh, X4, limbRow{}, false)
	rest := g.less(g.less(g.less(g.primes(3<<13), j), W), g.and(W, W))
	g.next()
	E := g.carry(g.and(g.sqr(r), rest))
	NE := g.spread(rowT+1, g.and(N, E))
	g.put(rowX, g.and(E, g.carry(W)))
	Er := g.less(g.and(E, g.primes(2)), r)
	g.next()
	F := g.mul(E, Jr, limbRow{}, true)
	g.put(rowF, F)
	start := g.less(g.primes(1<<13), F)
	g.next()
	c := g.and(g.mul(J, NE, limbRow{}, true), start)
	N = g.carry(g.and(c, c))
	g.put(rowV, g.and(Er, N))
	U := g.less(g.and(E, g.primes(2)), N)
	g.put(rowN, N)
	g.next()
	g.hand(N, U)
}

// turn transposes four vectors.
func (g *rows) turn(a [4]*value) (t [4]*value) {
	for i := range t {
		t[i] = g.turnOne(a, int64(i))
	}
	return t
}

// turnOne has lane i of each.
func (g *rows) turnOne(a [4]*value, i int64) *value {
	pair := [4]int64{i % 2, 4 + i%2, 2 + i%2, 6 + i%2}
	return g.gather(g.gather(a[0], a[1], pair), g.gather(a[2], a[3], pair), [4]int64{i &^ 1, i | 1, 4 + i&^1, 4 + i | 1})
}

// pause is a fence if BP is not zero. It keeps Sapphire Rapids at its clock, also beside a busy thread (chapter 11).
func pause(f *file, n int) {
	f.note(pacing, "PACED")
	f.TESTL(EBP, EBP)
	f.JEQ(f.to(fmt.Sprint("free", n)))
	f.LFENCE()
	f.label(fmt.Sprint("free", n))
}

func tangents(f *file) {
	g, masks := &rows{graph: newGraph()}, maskSet{lane1}
	held := []int{0, 1, 2, 3, 4, 5}
	f.begin("ifma521double", "Doubles the state BX times, each time with a change of sign.")
	f.onLine("loop")
	pause(f, 0)
	f.timed(f.unit, held, func() {
		g.slack, g.when = 14, [][2]int{{0, 20}, {8, 35}, {34, 48}, {86, 6}, {110, 9}, {120, 33}, {156, 25}}
		g.double(false)
		g.flush(f, &masks)
	})
	f.DECL(EBX)
	f.JNE(f.to("loop"))
	f.RET()

	f.begin("ifma521add", "Takes the state S to −2S + T, for the point T behind the rows.")
	f.timed(f.unit, held, func() {
		g.slack, g.when = 17, [][2]int{{0, 18}, {18, 27}, {54, 48}, {88, 4}, {174, 2}, {94, 39}, {127, 33},
			{144, 18}, {190, 33}, {228, 33}, {253, 33}, {293, 8}, {388, 18}, {322, 45}, {355, 20}, {316, 18}, {403, 31}, {439, 30}}
		X, N, Z := g.double(true)
		g.addition(X, N, Z, func(k int) *value { return g.graph.spread(pointAt(0, k), addend521(0, k)) },
			func(k int) *value { return g.graph.spread(pointAt(1, k), addend521(1, k)) })
		g.flush(f, &masks)
	})
	f.RET()
}
