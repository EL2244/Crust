package main

import (
	"math/big"

	. "github.com/mmcloughlin/avo/reg"
)

// The chain of [k]P on P-384 works on one point, so an element lies across the lanes (chapter 10): its even limbs in one
// vector and its odd limbs in another. Then limb j of one factor times a vector of the other falls on every second
// column from some column on, and six sums, by that column, hold a product. x, z and units are those of ifma384.go.
type halfRows [2]*value

// A line384 writes rows.
type line384 struct{ *rows }

// Every limb of a product is at least rowLift, so that moved can take a carry (below 2^35) from it, and at most fresh384Row.
// Both are chosen with room; put and hand check them.
const rowLift, fresh384Row = 1 << 38, 1<<48 + 1<<44

func byParity(limb func(k int) int64) (x [2][4]int64) {
	for k := range 8 {
		x[k%2][k/2] = limb(k)
	}
	return x
}

func (g line384) number(limb func(k int) int64) halfRows {
	x := byParity(limb)
	return halfRows{g.constant(x[0]), g.constant(x[1])}
}
func (g line384) and(a, b halfRows) halfRows  { return halfRows{g.add(a[0], b[0]), g.add(a[1], b[1])} }
func (g line384) less(a, b halfRows) halfRows { return halfRows{g.sub(a[0], b[0]), g.sub(a[1], b[1])} }
func (g line384) twice(a halfRows) halfRows   { return g.and(a, a) }

// near384 is n·p with about n units in each limb.
func near384(n int64) []int64 {
	l := limbs384(n, n-1)
	l[0], l[1], l[2] = l[0]+1<<48, l[1]+1<<48-1, l[2]-1
	return l
}

// lessAbove is a + 2p − b.
func (g line384) lessAbove(a, b halfRows) halfRows {
	return g.less(g.and(a, g.number(func(k int) int64 { return near384(2)[k] })), b)
}

// turned moves lane l to lane l + n, and round. below moves each lane up by one, and puts c into lane 0.
func (g line384) turned(a *value, n int64) *value {
	return g.pick(a, [4]int64{-n & 3, (1 - n) & 3, (2 - n) & 3, (3 - n) & 3})
}
func (g line384) below(a *value, c int64) *value {
	if c == 0 {
		return g.align(3, g.zero(), a)
	}
	return g.align(3, g.constant(all(c)), a)
}

// cut splits z·d into what stays in a limb, on top of the low four bytes of s or of zeros, and what goes to the next.
func (g line384) cut(s, d *value) *value {
	even, odd := uint64(0x8080_0100_8080_8080), uint64(0x8080_0908_8080_8080) // as in times384
	bytes, mask := g.constant([4]int64{int64(even), int64(odd), int64(even), int64(odd)}), byteMask
	if s == nil {
		mask = allLanes
	}
	return g.sixBytes(mask, s, d, bytes)
}

// carriedUp adds to each limb what the one below passes on. Limb 0 gets c, and limb 7 passes nothing on.
func (g line384) carriedUp(low, up halfRows, c int64) halfRows {
	return halfRows{g.add(low[0], g.below(up[1], c)), g.add(low[1], up[0])}
}

// moved is x⁴·a. With h[j] = a[4 + j], limb j is a[j − 4] + h[j] + h[j − 2] + z·(h[j − 2] − h[j]).
func (g line384) moved(a halfRows) halfRows {
	var low, up halfRows
	for i, x := range a {
		r := g.turned(x, 2)
		before := g.op("VPERMQ", 2<<2|3<<4, lane1|lane2, g.zero(), nil, x, unknown)
		before.ranges[1], before.ranges[2] = x.ranges[2], x.ranges[3]
		d := g.subIn(lane0|lane1, before, before, r)
		low[i], up[i] = g.add(g.add(r, before), g.cut(nil, d)), g.sar(d, 16)
	}
	require(up[1].ranges[3] == span{}, "a carry out of limb 7")
	return g.carriedUp(low, up, 0)
}

// A term is the product of a row, given with x⁴ times it, and of an element whose limbs are read into all lanes.
type term384 struct {
	a, moved halfRows
	b        func(j int) *value
}

// sum returns start + Σ a·b, folded and carried. With c[j] the columns and h[j] = c[8 + j] for j < 4, limb j is worth
// s[j] + z·d[j] for s[j] = c[j] + h[j] + h[j − 2] and d[j] = h[j − 2] − h[j], as in fold384. What column 7 has above 48 bits
// joins h[0] first. A constant is added to each d[j] but d[7], so that it passes 2·rowLift or more to the limb above; a first
// pass finds how much. These constants are the differences of steps, and the seeds bring all up to a multiple of p.
func (g line384) sum(start halfRows, terms ...term384) halfRows {
	bare := line384{&rows{graph: newGraph()}}.folded(start, terms, byParity(func(int) int64 { return 0 }), [2][5]int64{})
	var steps [2][5]int64 // what lane 0 gets from below, then the four lanes
	rest := big.NewInt(-rowLift)
	for i := range steps {
		for l := 3; l >= 0; l-- { // d[7] gets none
			step := (rowLift<<17 - bare[i].ranges[l].lo) * int64(oneIf(2*l+i < 7))
			steps[i][l] = steps[i][l+1] - step
			rest.Sub(rest, new(big.Int).Lsh(big.NewInt(step), uint(48*(2*l+i)+32)))
		}
	}
	seven := int64(0) // keeps column 7 from being negative
	if start[1] != nil {
		seven = max(0, -start[1].ranges[3].lo)
	}
	rest.Mod(rest.Sub(rest, new(big.Int).Lsh(big.NewInt(seven), 48*7)), p384)
	seeds := byParity(func(k int) int64 { return steps[k%2][k/2] + bitsOf(rest, 48*k, 48) + seven*int64(k/7) })
	return g.folded(start, terms, seeds, steps)
}

// folded returns the limbs, or without steps the differences d. from[o] has the columns o, o + 2, o + 4 and o + 6. Turned
// and added up, they give c[j] + h[j]; less is steps − h, and before the same one lane up.
func (g line384) folded(start halfRows, terms []term384, seeds [2][4]int64, steps [2][5]int64) halfRows {
	var low, high, from [6]*value
	for i := range 2 {
		if low[i] = g.constant(seeds[i]); start[i] != nil {
			low[i] = g.add(start[i], low[i])
		}
	}
	onto := func(x **value, multiply func(sum, a, b *value) *value, a, b *value) {
		if *x == nil {
			*x = g.zero()
		}
		*x = multiply(*x, a, b)
	}
	for _, t := range terms {
		for j := range 8 {
			for i, a := range []halfRows{t.a, t.moved}[j/4] {
				onto(&high[i+j%4+1], g.mulHigh, a, t.b(j))
				onto(&low[i+j%4], g.mulLow, a, t.b(j))
			}
		}
	}
	for o := range from {
		switch from[o] = low[o]; {
		case terms == nil && o > 1:
			from[o] = g.constant(all(0))
		case o == 5:
			from[o] = g.shl(high[o], 4)
		case high[o] != nil:
			from[o] = g.add(low[o], g.shl(high[o], 4))
		}
	}
	var low48, up, d halfRows
	var seven *value
	for i := 1; i >= 0; i-- {
		one, two := g.turned(from[2+i], 1), g.turned(from[4+i], 2)
		if i == 0 {
			one = g.addIn(lane0, one, one, g.turned(g.sar(seven, 48), 1))
		}
		whole, step := g.add(g.add(from[i], two), one), g.constant([4]int64(steps[i][1:]))
		less := g.subIn(lane0|lane1, step, step, two)
		less = g.subIn(lane0, less, less, one)
		before := g.below(less, steps[i][0])
		seven, d[i] = whole, g.sub(less, before)
		if steps != ([2][5]int64{}) {
			v := g.add(g.sar(g.sub(whole, before), 32), d[i])
			low48[i], up[i] = g.cut(g.sub(whole, before), v), g.shr(v, 16)
		}
	}
	if low48[0] == nil {
		return d
	}
	return g.carriedUp(low48, up, rowLift)
}

// The rows lie side by side at R9. The state stands for x = X/Z², 2y = N/Z³, and f1·f2 + f3·N is the numerator of the
// tangent. N, f1 and x⁴·f1 stay in Y0 to Y5. The others hold factors within a step, and the point that is added.
const lineX, lineN, lineZ, lineF2, lineF3, lineA, lineB, lineC, lineD, lineE, linePoint, lineRows = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12

// lineSpan bounds the limbs of a row of the state, of f1 (lineA) and of x⁴·f1 (lineB).
func lineSpan(i int) span {
	return map[int]span{lineX: {rowLift, 2 * fresh384Row}, lineF2: {0, 4 * fresh384Row}, lineB: {0, 4 * fresh384Row}, lineF3: {0, fresh384Row},
		lineN: {rowLift, fresh384Row}, lineZ: {rowLift, fresh384Row}, lineA: {rowLift, fresh384Row}}[i]
}

func (g line384) get(base Register, i int, s span) halfRows {
	return halfRows{g.load(byteAt(64*i, base), same(s.lo, s.hi)), g.load(byteAt(64*i+32, base), same(s.lo, s.hi))}
}
func (g line384) limbsAt(base Register, i int, s func(j int) span) func(j int) *value {
	return func(j int) *value { return g.graph.spread(byteAt(64*i+32*(j%2)+8*(j/2), base), s(j)) }
}
func (g line384) known(i int) func(j int) *value {
	return g.limbsAt(R9, i, func(int) span { return lineSpan(i) })
}

// keep stores a row, and returns its limbs. put does so for the state.
func (g line384) keep(i int, a halfRows) func(j int) *value {
	g.store(a[0], byteAt(64*i, R9))
	g.store(a[1], byteAt(64*i+32, R9))
	return g.limbsAt(R9, i, func(j int) span { return a[j%2].ranges[j/2] })
}
func (g line384) put(i int, a halfRows) func(j int) *value {
	within(a[:], func(int) ranges { return same(lineSpan(i).lo, lineSpan(i).hi) })
	return g.keep(i, a)
}

func (g line384) held() (N, f1, moved halfRows) {
	arrive := func(r, i int) halfRows {
		s := same(lineSpan(i).lo, lineSpan(i).hi)
		return halfRows{g.arrives(r, s), g.arrives(r+1, s)}
	}
	return arrive(0, lineN), arrive(2, lineA), arrive(4, lineB)
}
func (g line384) hand(N, f1, moved halfRows) {
	for r, a := range []halfRows{N, f1, moved} {
		s := lineSpan([]int{lineN, lineA, lineB}[r])
		within(a[:], func(int) ranges { return same(s.lo, s.hi) })
		g.leave(a[0], 2*r)
		g.leave(a[1], 2*r+1)
	}
}

func (g line384) negative(a halfRows) halfRows {
	zero := g.constant(all(0))
	return g.less(halfRows{zero, zero}, a)
}

// The steps of the chain. They place and order their values by hand, and TestLine384 holds them to these lines.
// doubleLine384 takes the state to minus its double (catalogue, dbl-line-neg-5m3s), and addLine384 to minus its sum with
// the point (x, n/2) (madd-line-neg-8m3s). If H = 0, Z becomes zero.
const doubleLine384 = `
	L = f1*f2 + f3*N; q = N*N; b = q*X
	Z = N*Z
	D = L*L - 3*b
	X ~ D + b; N = 2*L*D + q*q
	f1 ~ D; f2 ~ D; f3 ~ L`
const addLine384 = `
	zz = Z*Z; nz = n*Z
	H = x*zz - X; r = nz*zz - N
	I = 4*H*H; Z = 2*H*Z
	V = X*I; J = H*I
	e = r*r - J - 3*V
	X ~ e + V; N = 2*J*N + 2*r*e
	f1 ~ e; f2 ~ e - J; f3 ~ r`

func (g line384) double() {
	N, f1, movedF := g.held()
	movedN, none := g.moved(N), halfRows{}
	L := g.sum(none, term384{f1, movedF, g.known(lineF2)}, term384{N, movedN, g.known(lineF3)})
	q := g.sum(none, term384{N, movedN, g.known(lineN)})
	limbsQ, movedQ := g.keep(lineA, q), g.moved(q)
	b := g.sum(none, term384{q, movedQ, g.known(lineX)})
	rest := g.less(g.negative(b), g.twice(b))
	limbsL, twiceL := g.put(lineF3, L), g.keep(lineB, g.twice(L))
	Z := g.sum(none, term384{N, movedN, g.known(lineZ)})
	g.put(lineZ, Z)
	D := g.sum(rest, term384{L, g.moved(L), limbsL})
	g.put(lineX, g.and(D, b))
	g.put(lineF2, D)
	movedD := g.moved(D)
	N = g.sum(none, term384{q, movedQ, limbsQ}, term384{D, movedD, twiceL})
	g.put(lineN, N)
	g.hand(N, D, movedD)
}

// addition finds the point in the rows from linePoint on.
func (g line384) addition(column span) {
	N, _, _ := g.held()
	none := halfRows{}
	X, Z := g.get(R9, lineX, lineSpan(lineX)), g.get(R9, lineZ, lineSpan(lineZ))
	point := func(i int) func(j int) *value { return g.limbsAt(R9, linePoint+i, func(int) span { return column }) }
	movedZ, twiceZ := g.moved(Z), g.keep(lineA, g.twice(Z))
	zz := g.sum(none, term384{Z, movedZ, g.known(lineZ)})
	nz := g.keep(lineB, g.sum(none, term384{Z, movedZ, point(1)}))
	movedZZ, movedX, movedN := g.moved(zz), g.moved(X), g.moved(N)
	H := g.sum(g.negative(X), term384{zz, movedZZ, point(0)})
	fourH, movedH := g.keep(lineC, g.twice(g.twice(H))), g.moved(H)
	r := g.sum(g.negative(N), term384{zz, movedZZ, nz})
	limbsR, twiceR, movedR := g.put(lineF3, r), g.keep(lineD, g.twice(r)), g.moved(r)
	I := g.keep(lineE, g.sum(none, term384{H, movedH, fourH}))
	g.put(lineZ, g.sum(none, term384{H, movedH, twiceZ}))
	V := g.sum(none, term384{X, movedX, I})
	J := g.sum(none, term384{H, movedH, I})
	twiceJ := g.keep(lineA, g.twice(J))
	rest := g.less(g.less(g.negative(J), V), g.twice(V))
	e := g.sum(rest, term384{r, movedR, limbsR})
	g.put(lineX, g.and(e, V))
	g.put(lineF2, g.lessAbove(e, J))
	movedE := g.moved(e)
	N = g.sum(none, term384{N, movedN, twiceJ}, term384{e, movedE, twiceR})
	g.put(lineN, N)
	g.hand(N, e, movedE)
}
