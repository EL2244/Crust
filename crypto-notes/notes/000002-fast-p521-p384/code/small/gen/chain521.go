package main

import (
	"fmt"
	"slices"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// Two elements of P-521 side by side, with their limbs across the lanes (chapter 10). Word 2l + e of register v is limb
// 10 − 4v − l of element e. The last place of register 2 is a pad, on which nothing depends.
type duo [3]*value

const even, odd = lane0 | lane2, lane1 | lane3

type pairs struct {
	*graph
	base Register
	rows int
	used int // rows of memory handed out
}

func (v *value) lane(i int) *span { return &v.half(i / 4)[i%4] }

// from gives lane i of v the range of lane at(i) of the sources, one behind the other.
func (v *value) from(at func(i int) int, sources ...*value) *value {
	var r [8]span
	for i := range r {
		r[i] = *sources[at(i)/8].lane(at(i) % 8)
	}
	for i := range r {
		*v.lane(i) = r[i]
	}
	return v
}

func (g *pairs) each(f func(v int) *value) (p duo) {
	for v := range p {
		p[v] = f(v)
	}
	if p[2].words == nil {
		*p[2].lane(6), *p[2].lane(7) = pad, pad
	}
	return p
}

// limbs is the constant with x(k, e) in limb k of element e.
func (g *pairs) limbs(x func(k, e int) int64) duo {
	return g.each(func(v int) *value {
		return g.eight(func(l, h int) int64 { return x(max(10-4*v-2*h-l/2, 0), l%2) })
	})
}

// align drops n places of low and takes as many from high.
func (g *pairs) align(n int, low, high *value) *value {
	return g.op("VALIGNQ", 2*n, allLanes, nil, high, low, unknown).from(func(i int) int { return i + 2*n }, low, high)
}

// of puts element e of a beside element h of a.
func (g *pairs) of(a duo, e, h int) duo {
	return g.each(func(v int) *value {
		return g.op("VPSHUFD", 0x44+e*0x0a+h*0xa0, allLanes, nil, nil, a[v], unknown).from(func(i int) int { return i&^1 + []int{e, h}[i%2] }, a[v])
	})
}

// firsts puts the first element of a beside that of b.
func (g *pairs) firsts(a, b duo) duo {
	return g.each(func(v int) *value {
		return g.op("VPUNPCKLQDQ", nothing, allLanes, nil, a[v], b[v], unknown).from(func(i int) int { return i&^1 + i%2*8 }, a[v], b[v])
	})
}

// seconds puts the second element of a beside that of b.
func (g *pairs) seconds(a, b duo) duo {
	return g.each(func(v int) *value {
		return g.op("VPUNPCKHQDQ", nothing, allLanes, nil, a[v], b[v], unknown).from(func(i int) int { return i | 1 + i%2*8 }, a[v], b[v])
	})
}

// row is a line of 64 bytes in the room of the unit.
func (g *pairs) row(i int) Mem { return at(stride*(i%11)+i/11*8, g.base) }

func (g *pairs) put(x *value) Mem {
	g.used++
	g.store(x, g.row((g.used-1)%g.rows))
	return g.row((g.used - 1) % g.rows)
}

// up moves each limb k to k + 7, where its carry and its high halves belong.
func (g *pairs) up(x duo) duo { return duo{g.align(3, x[1], x[2]), x[0], x[1]} }

func (g *pairs) shift(a duo, by func(k int) int) duo {
	n := g.limbs(func(k, _ int) int64 { return int64(max(by(k), -by(k))) })
	return g.each(func(v int) *value {
		switch c := n[v]; {
		case len(c.words) == 1 && by(0) > 0:
			return g.shl(a[v], int(c.words[0]))
		case len(c.words) == 1:
			return g.shr(a[v], int(c.words[0]))
		case by(0) > 0:
			return g.op("VPSLLVQ", nothing, allLanes, nil, a[v], c, func(a, n span) span { return shiftedUp(a, n.lo) })
		}
		return g.op("VPSRLVQ", nothing, allLanes, nil, a[v], n[v], func(a, n span) span { return span{natural(a).lo >> n.lo, a.hi >> n.lo} })
	})
}

// windows has, for each x, the limbs x down to x − 3 of a, where −k stands for twice limb 11 − k.
func (g *pairs) windows(a duo) (w [11]*value) {
	w[10], w[6] = a[0], a[1]
	for n := 1; n < 4; n++ {
		w[10-n], w[6-n] = g.align(n, a[0], a[1]), g.align(n, a[1], a[2])
	}
	for n := 1; n < 4; n++ {
		w[3-n] = g.align(n, w[3], g.add(a[0], a[0]))
	}
	return w
}

// mul returns a·b, carried, with raise[e] units on each limb of element e. If one is 0 or 1, that element of b
// multiplies both of a. The limbs of b are read from memory.
func (g *pairs) mul(a, b duo, one int, raise [2]int64, split bool) duo {
	return g.carry(g.columns(a, b, one, g.start(raise), split), raise)
}

// start is p less the raise, which is worth as much in the limb above.
func (g *pairs) start(raise [2]int64) duo {
	if raise == [2]int64{} {
		return duo{g.zero(), g.zero(), g.zero()}
	}
	return g.limbs(func(k, e int) int64 { return int64(oneIf(raise[e] > 0)) * (1<<width521(k) - 1 - raise[e]) })
}

func (g *pairs) columns(a, b duo, one int, start duo, split bool) duo {
	doubled := []*value{g.add(b[0], b[0]), g.add(b[1], b[1])}
	var plain, twice []Mem
	for v := range b {
		plain = append(plain, g.put(b[v]))
	}
	for v := range doubled {
		twice = append(twice, g.put(doubled[v]))
	}
	limb := func(c int, double bool) *value {
		v, l := (10-c)/4, (10-c)%4
		x, m := b[v], plain[v]
		if double {
			x, m = doubled[v], twice[v]
		}
		if one != nothing {
			return g.spread(m.Offset(16*l+8*one), *x.lane(2*l + one))
		}
		r, s := *x.lane(2 * l), *x.lane(2*l + 1)
		return g.pair(m.Offset(16*l), ranges{r, s, r, s})
	}
	w := g.windows(a)
	return g.sums(start, split, func(x, c int) (*value, *value) { return w[(x+11)%11], limb(c, x < 0) })
}

// planes multiplies by the two elements behind base, whose limbs lie in r.
func (g *pairs) planes(a duo, base Mem, r func(k int) span, start duo, split bool) duo {
	w := g.windows(a)
	return g.sums(start, split, func(x, c int) (*value, *value) {
		u := w[(x+11)%11]
		if x < 0 {
			u = g.add(u, u)
		}
		return u, g.pair(base.Offset(8*stride*c), same(r(c).lo, r(c).hi))
	})
}

// sums adds up the products of window x and limb c.
func (g *pairs) sums(start duo, split bool, term func(x, c int) (*value, *value)) duo {
	low, high := start, duo{g.zero(), g.zero(), g.zero()}
	var others [2]duo // second chains, if the product runs alone
	for c := range 11 {
		if split {
			if c == 1 {
				others = [2]duo{{g.zero(), g.zero(), g.zero()}, {g.zero(), g.zero(), g.zero()}}
			}
			if c > 0 {
				low, high, others = others[0], others[1], [2]duo{low, high}
			}
		}
		for v := range 3 {
			s := []int{3, 10, 6}[v]
			x, y := term(s-c, c)
			high[v] = g.mulHigh(high[v], x, y)
			x, y = term(10-4*v-c, c)
			low[v] = g.mulLow(low[v], x, y)
		}
	}
	for v := range others[0] {
		if split {
			low[v], high[v] = g.add(low[v], others[0][v]), g.add(high[v], others[1][v])
		}
	}
	high = g.shift(high, func(k int) int { return 52 - width521(below521(k)) })
	return g.each(func(v int) *value { return g.add(low[v], high[v]) })
}

func (g *pairs) carry(c duo, raise [2]int64) duo {
	over := g.up(g.shift(c, func(k int) int { return -width521(k) }))
	ones := g.limbs(func(k, _ int) int64 { return 1<<width521(k) - 1 })
	above := g.limbs(func(k, e int) int64 { return raise[e] << width521(k) })
	return g.each(func(v int) *value {
		if raise == [2]int64{} {
			return g.add(g.op("VPANDQ", nothing, allLanes, nil, c[v], ones[v], func(_, b span) span { return span{0, b.hi} }), over[v])
		}
		return g.add(g.op("VPTERNLOGQ", 0xea, allLanes, c[v], ones[v], above[v], func(ones, b span) span { return plus(b, span{0, ones.hi}) }), over[v])
	})
}

// ranged reads or receives a duo whose limb k of element e lies in r(k, e).
func (g *pairs) ranged(get func(v int) *value, r func(k, e int) span) duo {
	return g.each(func(v int) *value {
		x := get(v)
		for i := range 8 {
			*x.lane(i) = r(max(10-4*v-i/2, 0), i%2)
		}
		return x
	})
}

func (g *pairs) hand(p duo, to int, r func(k, e int) span) {
	for v, x := range p {
		for i := range 8 - 2*(v/2) {
			s, t := *x.lane(i), r(10-4*v-i/2, i%2)
			require(t == span{} || t.lo <= s.lo && s.hi <= t.hi, fmt.Sprintf("a limb leaves its range: %x, %x", s, t))
		}
		if to != nothing {
			g.leave(x, to+v)
		}
	}
}

// raisedQ is the number of units by which q is held up, so that e = q − s has no negative limb.
var raisedQ int64 = 2

// twicePairs is TWICE. In the loop q = H − t stands for H, and eta lacks its last factor F, so that the third product
// waits for the first alone:
//
//	(ee, G) = (e, s)·e, (ww, tt) = (w, t)², (s, eta) = (ee, eta)·(G, F), F = G − ww, (q, t) = (tt − F, F)·F
func twicePairs(f *file) {
	defer func(w int) { zenWindow = w }(zenWindow)
	zenWindow = 16
	g, set := &pairs{graph: halvedGraph(), base: R9, rows: 22}, new(maskSet)
	units := func(lo, hi [2]int64) func(k, e int) span {
		return func(k, e int) span {
			if hi[e] == 0 {
				return span{}
			}
			return span{max(0, lo[e]<<width521(k)-1<<14), hi[e]<<width521(k) + 1<<14}
		}
	}
	fresh := func(k, _ int) span { return ifma521.fresh(k) }
	qtIn, fIn := units([2]int64{raisedQ, 0}, [2]int64{4, 1}), units([2]int64{}, [2]int64{0, 3})
	seIn := units([2]int64{}, [2]int64{1, 1})
	turn := func(i int, out bool) { // between the planes and three rows
		for k := range 11 {
			a, b := at(stride*k+4+2*i, R9), g.row(11+3*i+(10-k)/4).Offset(16*((10-k)%4))
			if out {
				a, b = b, a
			}
			f.VMOVDQU(a, X0)
			f.VMOVDQU(X0, b)
		}
	}
	turn(0, false)
	turn(1, false)
	read := func(i int) duo {
		return g.ranged(func(v int) *value { return g.load(g.row(11+3*i+v), ranges{}) }, fresh)
	}
	se, tH := read(0), read(1)
	Ht, zero := g.of(tH, 1, 0), g.limbs(func(k, e int) int64 { return int64(1-e) * (3<<width521(k) - 3) })
	g.hand(g.each(func(v int) *value { x := g.add(Ht[v], zero[v]); return g.subIn(even, x, x, tH[v]) }), 0, qtIn)
	g.hand(se, 3, seIn)
	g.hand(g.limbs(func(k, e int) int64 { return int64(oneIf(k == 0)) }), 6, fIn)
	g.flush(f, set)

	state := func() (qt, se, F duo) {
		in := func(r int, s func(k, e int) span) duo {
			return g.ranged(func(v int) *value { return g.arrives(r+v, ranges{}) }, s)
		}
		return in(0, qtIn), in(3, seIn), in(6, fIn)
	}
	f.onLine("loop")
	*set = nil
	f.timed(f.unit, registersFrom(0, 9), func() {
		qt, se, F := state()
		ss, tt := g.of(se, 0, 0), g.of(qt, 1, 1)
		es := g.each(func(v int) *value { return g.subIn(even, ss[v], qt[v], se[v]) })
		wt := g.each(func(v int) *value { return g.addIn(even, tt[v], es[v], tt[v]) })
		eG := g.mul(es, es, 0, [2]int64{0, 2}, true)
		tw := g.squares(wt, [2]int64{4, 0})
		next := g.mul(g.each(func(v int) *value { return g.blend(odd, eG[v], se[v]) }), g.seconds(eG, F), nothing, [2]int64{}, true)
		F = g.each(func(v int) *value { return g.sub(eG[v], tw[v]) })
		for v := range F { // the first element is not used
			F[v].ranges[0], F[v].ranges[2], F[v].upper[0], F[v].upper[2] = pad, pad, pad, pad
		}
		FF := g.of(F, 1, 1)
		qt = g.mul(g.each(func(v int) *value { return g.subIn(even, FF[v], tw[v], FF[v]) }), F, 1, [2]int64{raisedQ, 0}, true)
		g.hand(qt, 0, qtIn)
		g.hand(next, 3, seIn)
		g.hand(F, 6, fIn)
		g.flush(f, set)
	})
	f.DECQ(R10)
	f.JNE(f.to("loop"))

	g.used = 0
	qt, se, F := state()
	eta, tq := g.mul(se, F, 1, [2]int64{}, false), g.of(qt, 1, 0)
	for i, p := range []duo{g.carry(g.each(func(v int) *value { return g.blend(odd, se[v], eta[v]) }), [2]int64{}),
		g.carry(g.each(func(v int) *value { return g.addIn(odd, tq[v], tq[v], qt[v]) }), [2]int64{})} {
		g.hand(p, nothing, fresh)
		for v, x := range p {
			g.store(x, g.row(11+3*i+v))
		}
	}
	g.flush(f, set)
	turn(0, true)
	turn(1, true)
	f.RET()
}

// squares returns the squares of both elements, which change places, from 18 products of two windows: place l of
// w[x]·w[y] belongs to column x + y − 2l. The columns from 10, 2 and 5 down in steps of two are summed apart. Those
// below zero come out twice as large, each term even, and are halved.
func (g *pairs) squares(a duo, raise [2]int64) duo {
	w, tops := g.windows(a), [3]int{10, 2, 5}
	column := func(i, l int) int { return (tops[i] - 2*l + 11) % 11 }
	halved := func(i, l int) int64 { return int64(oneIf(tops[i] < 2*l)) }
	each := func(i int, x func(l, e int) int64) *value {
		return g.eight(func(l, h int) int64 { return x(2*h+l/2, l%2) })
	}
	var low, high duo
	for i := range low {
		low[i], high[i] = each(i, func(l, e int) int64 {
			return int64(oneIf(raise[1-e] > 0)) * (1<<width521(column(i, l)) - 1 - raise[1-e]) << halved(i, l)
		}), g.zero()
	}
	for n := range 6 {
		for i, s := range tops {
			var found [][2]int
			for y := range 11 {
				for x := range y + 1 {
					if (x+y)%11 == s {
						found = append(found, [2]int{x, y})
					}
				}
			}
			x, y := found[n][0], found[n][1]
			u, v := w[x], w[y]
			if k := oneIf(x != y) + oneIf(x+y > s); k == 2 {
				u, v = g.add(u, u), g.add(v, v)
			} else if k == 1 {
				v = g.add(v, v)
			}
			high[i], low[i] = g.mulHigh(high[i], u, v), g.mulLow(low[i], u, v)
		}
	}
	low[1] = g.op("VPSRLVQ", nothing, allLanes, nil, low[1], each(1, func(l, _ int) int64 { return halved(1, l) }),
		func(a, n span) span { return span{a.lo >> n.lo, a.hi >> n.lo} })
	for i := range high {
		by := each(i, func(l, _ int) int64 { return int64(52-width521(column(i, l))) - halved(i, l) })
		if len(by.words) == 1 {
			high[i] = g.shl(high[i], int(by.words[0]))
		} else {
			high[i] = g.op("VPSLLVQ", nothing, allLanes, nil, high[i], by, func(a, n span) span { return shiftedUp(a, n.lo) })
		}
	}
	back := func(r duo, v, d int) *value { // the columns d above the limbs of register v
		var sources []*value
		var index [8]int64
		for l := range 4 - v/2 {
			for i := range tops {
				for m := range 4 - i/2 {
					if column(i, m) == (10-4*v-l+d)%11 {
						if !slices.Contains(sources, r[i]) {
							sources = append(sources, r[i])
						}
						at := int64(8*slices.Index(sources, r[i]) + 2*m)
						index[2*l], index[2*l+1] = at+1, at
					}
				}
			}
		}
		return g.op("VPERMT2Q", nothing, allLanes, sources[0], g.eight(func(l, h int) int64 { return index[4*h+l] }), sources[1],
			unknown).from(func(i int) int { return int(index[i]) }, sources...)
	}
	return g.carry(g.each(func(v int) *value { return g.add(back(low, v, 0), back(high, v, 4)) }), raise)
}

// mix takes the first element of a and the second of b.
func (g *pairs) mix(a, b duo) duo {
	return g.each(func(v int) *value { return g.blend(odd, a[v], b[v]) })
}
func (g *pairs) and(a, b duo) duo { return g.each(func(v int) *value { return g.add(a[v], b[v]) }) }
func (g *pairs) andIn(mask int, old, a, b duo) duo {
	return g.each(func(v int) *value { return g.addIn(mask, old[v], a[v], b[v]) })
}
func (g *pairs) lessIn(mask int, old, a, b duo) duo {
	return g.each(func(v int) *value { return g.subIn(mask, old[v], a[v], b[v]) })
}

// stepPairs is STEP, with the names of stepUnit. In the loop w stands as K·u, and e·EEE is made as eE·EE.
func stepPairs(f *file) {
	defer func(w int) { zenWindow = w }(zenWindow)
	zenWindow = 16
	g, set := &pairs{graph: halvedGraph(), base: R9, rows: 33}, new(maskSet)
	units := func(lo, hi [2]int64) func(k, e int) span {
		return func(k, e int) span {
			if hi[e] == 0 {
				return span{}
			}
			return span{max(0, lo[e]<<width521(k)-1<<14), hi[e]<<width521(k) + hi[e]<<14}
		}
	}
	none := [2]int64{}
	fresh := func(k, _ int) span { return ifma521.fresh(k) }
	ranges4 := []func(k, e int) span{units([2]int64{2, 0}, [2]int64{4, 1}), units(none, [2]int64{1, 1}),
		units(none, [2]int64{0, 3}), units(none, [2]int64{0, 2})}
	turn := func(out bool) {
		for i := range 3 {
			for k := range 11 {
				a, b := at(stride*k+14+2*i, R9), g.row(3*i+(10-k)/4).Offset(16*((10-k)%4))
				if out {
					a, b = b, a
				}
				f.VMOVDQU(a, X0)
				f.VMOVDQU(X0, b)
			}
		}
	}
	turn(false)
	read := func(i int) duo {
		return g.ranged(func(v int) *value { return g.load(g.row(3*i+v), ranges{}) }, fresh)
	}
	hand := func(p ...duo) {
		for i := range p {
			g.hand(p[i], 3*i, ranges4[i])
		}
	}
	z, eX, wb := read(0), read(1), read(2)
	hand(g.and(g.seconds(wb, eX), g.limbs(func(k, e int) int64 { return int64(1-e) * (3<<width521(k) - 3) })), g.mix(eX, z),
		g.of(wb, 0, 0), g.limbs(func(k, e int) int64 { return int64(oneIf(k == 0)) }))
	g.flush(f, set)
	state := func() (s [4]duo) {
		for i := range s {
			s[i] = g.ranged(func(v int) *value { return g.arrives(3*i+v, ranges{}) }, ranges4[i])
		}
		return s
	}

	f.onLine("loop")
	*set = nil
	f.timed(f.unit, registersFrom(0, 12), func() {
		s := state()
		bX, ez, jK, U := s[0], s[1], s[2], s[3]
		first, second := [2]int64{2, 0}, [2]int64{0, 2}
		nm := g.carry(g.planes(g.of(ez, 0, 0), ptr(R13), ifma521.loose, g.start(first), true), first)
		Xb := g.of(bX, 1, 0)
		hK := g.lessIn(even, jK, bX, Xb)
		c := g.columns(hK, g.lessIn(even, U, bX, Xb), nothing, g.limbs(func(k, e int) int64 { return int64(e) * (2<<width521(k) - 2) }), true)
		hN := g.carry(g.lessIn(odd, c, c, nm), none)
		by := g.eight(func(l, _ int) int64 { return int64(2 - l%2) })
		IM := g.each(func(v int) *value {
			return g.op("VPSLLVQ", nothing, allLanes, nil, hN[v], by, func(a, n span) span { return shiftedUp(a, n.lo) })
		})
		Ir := g.lessIn(odd, IM, g.of(nm, 1, 0), hN)
		B := g.mul(Ir, g.andIn(even, Ir, bX, g.and(Xb, Xb)), nothing, second, true)
		d := g.mul(IM, hK, 0, none, true)
		Er := g.lessIn(even, Ir, g.of(B, 1, 0), B)
		C1 := g.mul(g.firsts(Er, ez), Er, 0, none, true)
		C2 := g.mul(g.seconds(Er, d), g.firsts(Er, IM), nothing, none, true)
		ez = g.mul(g.seconds(C1, ez), C1, 0, none, true)
		swapped := g.of(C2, 1, 0)
		jj := g.and(C2, swapped)
		jK = g.andIn(odd, jj, jj, swapped)
		D := g.mul(jK, g.seconds(IM, d), nothing, none, true)
		c = g.planes(g.of(ez, 1, 1), ptr(R11), ifma521.fresh, g.start(first), true)
		bX = g.carry(g.andIn(odd, c, c, D), first)
		hand(bX, ez, jK, g.of(g.and(C1, D), 0, 0))
		g.flush(f, set)
	})
	f.SUBQ(imm8(8), R11)
	f.SUBQ(imm8(8), R13)
	f.DECQ(R10)
	f.JNE(f.to("loop"))

	g.used = 9
	s := state()
	bX, ez := g.carry(s[0], none), g.carry(s[1], none)
	w := g.carry(g.mul(s[2], s[3], 1, none, false), none)
	for i, p := range []duo{ez, g.mix(ez, bX), g.of(g.mix(bX, w), 1, 0)} {
		g.hand(p, nothing, fresh)
		for v, x := range p {
			g.store(x, g.row(3*i+v))
		}
	}
	g.flush(f, set)
	turn(true)
	f.RET()
}
