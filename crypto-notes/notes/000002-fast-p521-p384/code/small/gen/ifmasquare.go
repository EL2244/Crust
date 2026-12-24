package main

import (
	"fmt"
	"slices"

	. "github.com/mmcloughlin/avo/reg"
)

// square521 returns the columns of a², with each product of two limbs once: 66 of them. Its sums have no negative terms,
// so the ranges of the graph hold as they are, and a needs no stairs.
func square521(g *graph, a element, o offsets) (columns element) {
	twice := func(i int) *value { return g.add(a[i], a[i]).as("2·a%d", i) }
	rows := make([]row, 11)
	columns = make(element, 11)
	up := []int{5, 1, 8, 4, 0, 7, 3, 10, 6, 2, 9}
	for group := range slices.Chunk(up, min(lanes+1, 4)) { // side by side, since a sum waits four cycles for the one before
		for _, r := range group {
			var start [4]int64
			for l := range start {
				start[l] = start521(o, l, r)
			}
			rows[r] = row{g.seed(start).as("low %d", r), g.zero().as("high %d", r)}
		}
		for n := range 6 {
			for _, r := range group {
				// The pairs i ≤ j with i + j ≡ r lie around the i with 2i ≡ r. Off the diagonal they count twice, and t^11 = 2.
				i, j := (6*r+n)%11, (6*r+11-n)%11
				x, y := a[i], a[j]
				if i != j {
					x = twice(i)
				}
				if i+j >= 11 {
					y = twice(j)
				}
				rows[r] = row{g.mulLow(rows[r].low, x, y), g.mulHigh(rows[r].high, x, y)}
			}
		}
		for k := range columns {
			if j := below521(k); columns[k] == nil && rows[k].low != nil && rows[j].low != nil {
				columns[k] = g.add(rows[k].low, g.shl(rows[j].high, 52-width521(j))).as("column %d", k)
			}
		}
	}
	return columns
}

// halfSquare adds column c of the square of four limbs to x.
func halfSquare(g *graph, name string, multiply func(_, _, _ *value) *value, x *value, limb func(i int) *value, c int) *value {
	for i := max(0, c-3); 2*i <= c; i++ {
		y := limb(i)
		if 2*i < c {
			y = g.add(y, y).as("2·%s", y.name)
		}
		x = multiply(x, y, limb(c-i)).as("%s", name)
	}
	return x
}

// routine names the product or the square at the width of the moment.
func (p *ifmaField) routine(square bool) string {
	return fmt.Sprint(p.name, map[bool]string{false: "product", true: "square"}[square], lanes)
}

// sqr is SQR with a routine of its own.
func (p *ifmaField) sqr(f *file) {
	m := slices.Clone(p.masks)
	m.set(f)
	blocks(f, width(), width(), func() {
		g := newGraph()
		a := p.each(func(k int) *value { return g.load(plane(RSI, k), p.allLoose(k)).as("a%d", k) })
		p.finish(g, f, &m, len(p.masks), p.carry(g, p.call(g, f, &m, a, a, p.plain), p.plain))
	})
}
