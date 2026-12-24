package main

import (
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// rowF8 keeps the scale, behind the point that the chain adds.
const rowF8, joinBytes = 12, 8 * (16 + 12*13)

// The lanes lie so many doublings apart.
const apart521 = 3

// laneRow turns a lane of the element at base into a row.
func (g *rows) laneRow(base Mem, x *waiting, lane int64) (r limbRow) {
	for v := range r {
		var limbs [4]*value
		for l := range limbs {
			k := max(10-4*v-l, 0)
			limbs[l] = g.load(base.Offset(32*k), x.ranges(k))
		}
		r[v] = g.turnOne(limbs, lane)
	}
	return padded(r)
}

func init() { lanes521.routines = append(lanes521.routines, comb) }

// comb writes the routine. The lanes' points lie on y² = x³ − 3(8F)⁴·x + b′, where the chain adds them up: three times
// three doublings and an addition. Then (X/Z², N/(2Z³)) with Z times 8F is the result, as (2XZ, N, 2Z³).
func comb(f *file) {
	m, x, n, F := lanesComb521()
	for _, r := range []*waiting{x, n, F} {
		r.readBy = never
	}
	shape521.begin(f, m, "fastp521_comb", m.order(x, n, F), early521)
	f.label("join")
	f.note("the state of lane 3: Z = 1, U = 3X, V = X and F = N² + 3(8F)⁴")
	g, masks := &rows{graph: newGraph()}, maskSet{lane1}
	require(rowsAt+joinBytes <= m.slotsAt, "the rows of the join take the place of the digits")
	f.LEAQ(byteAt(rowsAt, RSP), R9)
	require(rowAt(rowF8, 0).Disp >= pointAt(1, 11).Disp, "the scale lies on the point")
	masks.set(f)
	X, N := g.laneRow(x.address(), x, 3), g.carry(g.laneRow(n.address(), n, 3))
	eight := g.laneRow(F.address(), F, 0)
	f8 := g.carry(g.shifted(eight, 3))
	scale := g.spread(rowF8, f8)
	g.start(X, N, g.one(), f8)
	g.emit(f, &masks)
	f.LEAQ(x.address().Offset(16), RSI)
	f.LEAQ(n.address().Offset(16), RDX)
	f.MOVL(I32(3), ECX)
	for k := range 11 { // as ifma521add reads them
		require(x.limbs[k].hi <= m.fresh(k).hi && n.limbs[k].hi <= m.loose(k).hi && min(x.limbs[k].lo, n.limbs[k].lo) >= 0, "the point has grown")
	}
	f.label("lane")
	f.MOVL(I32(apart521-1), EBX) // ifma521add has the last
	f.CALL(unitAt("ifma521double"))
	f.note("the point, sixteen bytes at a time, since the address steps (x86.go)")
	for h, base := range []Register{RSI, RDX} {
		for k := range 11 {
			f.VMOVDQU(byteAt(32*k, base), X6)
			f.VMOVDQU(X6, pointAt(h, k))
		}
	}
	f.CALL(unitAt("ifma521add"))
	f.SUBQ(imm8(8), RSI)
	f.SUBQ(imm8(8), RDX)
	f.DECL(ECX)
	f.JNE(f.to("lane"))

	s := g.state()
	z := g.carry(g.mul(s[rowZ], scale, limbRow{}, true))
	byZ := func(a limbRow) limbRow {
		c := g.mul(a, g.limbs(rowT, z), limbRow{}, true)
		return g.carry(g.and(c, c))
	}
	g.spread(rowT, z)
	g.pack(byZ(s[rowX]), s[rowN], byZ(g.carry(g.sqr(z))))
	g.emit(f, &masks)
	m.leave(f)
	shape521.writeTable(f)
}

// pack writes three rows as nine limbs of 58 bits each, below 2^62. They are cut side by side, in lanes.
func (g *rows) pack(x, y, z limbRow) {
	g.packLanes(func(k int) *value {
		v := (10 - k) / 4
		return g.turnOne([4]*value{x[v], y[v], z[v], z[v]}, int64((10-k)%4))
	})
}

// packLanes does so for the first three lanes of an element.
func (g *rows) packLanes(element func(k int) *value) {
	var out [9]*value
	put := func(j int, v *value) {
		if out[j] != nil {
			v = g.add(out[j], v)
		}
		out[j] = v
	}
	for i, k := range ifma521.limb {
		limb := element(k)
		j := min(ifma521.at[i]/58, 8)
		if at := ifma521.at[i] - 58*j; j == 8 || at+width521(k) <= 58 {
			put(j, g.shl(limb, at))
		} else {
			put(j, g.shl(g.low(limb, 58-at), at))
			put(j+1, g.shr(limb, 58-at))
		}
	}
	within(out[:], func(int) ranges { return same(0, 1<<62-1) })
	for c := range 3 {
		for _, j := range []int{5, 4, 0} {
			g.store(g.turnOne([4]*value(out[j:j+4]), int64(c)), at(9*c+j, R12))
		}
	}
}
