package main

import "testing"

// A pad that reaches the place of a limb stops the generator, also through sums, products and moves across lanes.
func TestPads(t *testing.T) {
	r := &rows{graph: newGraph()}
	var a limbRow
	for v := range a {
		a[v] = r.arrives(v, stateRanges(rowN, v))
	}
	put := func(x *value) func() {
		return func() { within(element{x}, func(int) ranges { return same(0, 1<<60) }) }
	}
	put(r.align(3, a[1], a[2]))()
	refuses(t, "is not within", put(a[2]))
	refuses(t, "is not within", put(r.add(a[0], r.align(1, a[2], a[0]))))
	refuses(t, "is not within", put(r.shr(r.pick(r.and(a, a)[2], [4]int64{3, 0, 1, 2}), 4)))
	refuses(t, "may be negative", func() { r.mulLow(a[0], a[1], a[2]) })

	g := &pairs{graph: halvedGraph()}
	all := func(k, e int) span { return span{0, 1 << 50} }
	p := g.ranged(func(v int) *value { return g.arrives(v, ranges{}) }, all)
	g.hand(p, nothing, all)
	refuses(t, "leaves its range", func() { g.hand(duo{p[2], p[1], p[0]}, nothing, all) })
	refuses(t, "leaves its range", func() { g.hand(duo{g.align(1, p[2], p[0]), p[1], p[2]}, nothing, all) })
	refuses(t, "leaves its range", func() {
		g.hand(duo{g.sub(p[0], g.of(p, 1, 0)[2]), p[1], p[2]}, nothing, func(k, e int) span { return span{-1 << 50, 1 << 50} })
	})
}
