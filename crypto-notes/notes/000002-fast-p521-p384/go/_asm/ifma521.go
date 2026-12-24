package main

import (
	"fmt"
	"slices"
)

// P-521 has eleven limbs, numbered by their exponent in the ring Z[t]/(t^11 − 2) (chapter 9).
// The limb above limb k in the order of bits is k + 7 modulo 11. A unit of limb k is 2^width521(k).
var ifma521 = &ifmaField{
	name:     "521",
	limbs:    11,
	a:        0,
	b:        11,
	fresh:    func(k int) span { return span{0, 1<<width521(k) + 1<<13} },
	loose:    func(k int) span { return span{0, 2<<width521(k) - 2} },
	multiple: multiple521,
	negation: multiple521(2),
	carrySum: func(g *graph, c element) element { return carry521(g, c, offsets{}) },
	stairs:   stairs521,
	product:  times521,
	gives:    "Its remarks name blocks and left factors. It returns columns, which the caller carries.",
	carry:    carry521,
	order:    upwards521,
	twice:    twice521(),
	step:     [5]offsets{{lift: [4]int64{4096, 512, 512, 512}}, {lift: [4]int64{4096, 512, 512, 512}}, lifted, lifted, lifted},
	plain:    lifted,
}

// upwards521 goes up the bits, as the product finishes its columns.
var upwards521 = []int{8, 4, 0, 7, 3, 10, 6, 2, 9, 5, 1}

func width521(k int) int {
	if k < 4 {
		return 48
	}
	return 47
}

func below521(k int) int { return (k + 4) % 11 }

func multiple521(n int64) (l []int64) {
	for k := range 11 {
		l = append(l, n<<width521(k)-n)
	}
	return l
}

// zero521 is a form of zero: units[k] units in limb k, taken off the limb above.
func zero521(units [11]int64) (z []int64) {
	for k := range units {
		z = append(z, units[k]<<width521(k)-units[below521(k)])
	}
	return z
}

// differences521 lists what times521 makes of its second factor: {i, j, k, l} is b[i] − b[j] − b[k] + b[l].
var differences521 = [][]int{{10}, {9}, {8}, {5}, {7, 10}, {6, 9}, {4, 10}, {3, 9}, {2, 8}, {1, 7}, {0, 6}, {2, 5}, {1, 4}, {0, 3},
	{2, 8, 5}, {1, 7, 4, 10}, {0, 6, 3, 9}}

// stairUnits521 returns the units of a form of zero that keeps these from being negative, for limbs in the ranges r
// (chapter 10).
func stairUnits521(r func(k int) span) (units [11]int64) {
	negative := func(c []int) bool {
		z, least := zero521(units), int64(0)
		for i, k := range c {
			if i == 0 || i == 3 {
				least += r(k).lo + z[k]
			} else {
				least -= r(k).hi + z[k]
			}
		}
		return least < 0
	}
	for {
		i := slices.IndexFunc(differences521, negative)
		if i < 0 {
			return units
		}
		units[differences521[i][0]]++
	}
}

func stairs521(r func(k int) span) []int64 { return zero521(stairUnits521(r)) }

// The columns of a product lie within 13·2^52, at most 416 units, of their value. So they start at 512·p or more.
var lifted = offsets{lift: all(512)}

// start521 is lift·p less the raise, which carry521 puts back.
func start521(o offsets, lane, k int) int64 {
	return (o.lift[lane]-o.raise[lane][k])<<width521(k) - o.lift[lane]
}

// A row has the sums of the low and of the high halves of its products.
type row struct{ low, high *value }

// times521 returns the columns of a·b. Row r is the sum of w(r − j)·b[j], where w(i) is a[i], or 2·a[11 + i] below zero.
// This Toeplitz matrix is cut twice, into nine blocks of three limbs by three (chapter 10). Rows 0 to 2
// are f + g + o + q, rows 3 to 5 z + y − g − o, rows 6 to 8 e + h − f − g, and rows 9 and 10 d + g − e − z. With
// w3(i) = w(i) + w(i − 3), w6(i) = w(i) + w(i − 6) and w9(i) = w6(i) + w6(i − 3), row i of a block is the sum over j < 3 of
//
//	f  w3(i − j)·(b[3+j] − b[9+j])        g  w(i − j)·(b[j] − b[6+j] − b[3+j] + b[9+j])   q  w9(i − j)·b[9+j]
//	e  w6(6 + i − j)·(b[j] − b[3+j])      o  w6(i − j)·(b[6+j] − b[9+j])                  y  w9(3 + i − j)·b[6+j]
//	z  w3(3 + i − j)·(b[j] − b[6+j])      h  w9(6 + i − j)·b[3+j]                         d  w9(9 + i − j)·b[j]
//
// where b[11] = 0. The sums run on from block to block: fg is f + g, fgo is f + g + o and fz is f + z.
func times521(g *graph, a, b element, o offsets) (columns element) {
	var w, w6, w9 func(i int) *value
	wraps := func(f *func(int) *value, i int) *value { x := (*f)(i + 11); return g.add(x, x) }
	w = func(i int) *value {
		if i < 0 {
			return wraps(&w, i)
		}
		return a[i]
	}
	w3 := func(i int) *value { return g.add(w(i), w(i-3)) }
	w6 = func(i int) *value {
		if i < 0 {
			return wraps(&w6, i)
		}
		return g.add(w(i), w(i-6))
	}
	w9 = func(i int) *value {
		if i < 0 {
			return wraps(&w9, i)
		}
		return g.add(w6(i), w6(i-3))
	}
	less := func(j, d int) *value { // b[j] − b[j + d], where b[11] = 0
		if j+d < 11 {
			return g.sub(b[j], b[j+d])
		}
		return b[j]
	}

	// term adds left·right to a row. sideBySide adds Σ left(at + i − j)·right(j) to rows[i] of each block, diagonal by
	// diagonal; the orders were picked by timing.
	term := func(s row, left, right *value) row {
		return row{g.mulLow(s.low, left, right), g.mulHigh(s.high, left, right)}
	}
	type block struct {
		name  string // and that of left
		rows  []row
		left  func(i int) *value
		at    int
		right func(j int) *value
		order [5]int
	}
	sideBySide := func(list ...*block) {
		for n := range 5 {
			for _, x := range list {
				g.note(fmt.Sprintf("%s(%d)", x.name, x.at+x.order[n]))
				for i := range x.rows {
					if j := i - x.order[n]; 0 <= j && j < 3 {
						x.rows[i] = term(x.rows[i], x.left(x.at+x.order[n]), x.right(j))
					}
				}
			}
		}
	}
	minus := func(x, y row) row { return row{g.sub(x.low, y.low), g.sub(x.high, y.high)} }

	// Sums begin with what the rows have to start from. Rows 3 to 5 get theirs through the high sums of rows 7 to 9, which
	// are moved up by five bits and added to them. A sum that is taken from another takes its start along, so there it
	// is added once more.
	starts := func(rows ...int) *value {
		var x [4]int64
		for l := range x {
			for _, r := range rows {
				x[l] += start521(o, l, r)
			}
		}
		return g.seed(x)
	}
	through := func(r int) *value {
		var x [4]int64
		for l := range x {
			if x[l] = start521(o, l, r) >> 5; x[l]<<5 != start521(o, l, r) {
				fail("a lift is not a multiple of 32")
			}
		}
		return g.seed(x)
	}
	f := &block{"f, by w3", []row{{starts(0), g.zero()}, {starts(1), g.zero()}, {starts(2), g.zero()}}, w3, 0,
		func(j int) *value { return less(3+j, 6) }, [5]int{-1, 1, 0, -2, 2}}
	e := &block{"e, by w6", []row{{starts(6, 0), g.zero()}, {starts(7, 1), through(3)}, {starts(8, 2), through(4)}}, w6, 6,
		func(j int) *value { return less(j, 3) }, [5]int{2, 1, 0, -1, -2}}
	sideBySide(f, e)
	fg := &block{"g onto f, by w", slices.Clone(f.rows), w, 0, func(j int) *value { return g.sub(less(j, 6), less(3+j, 6)) }, [5]int{-2, -1, 0, 1, 2}}
	sideBySide(fg)
	g.note("e − fg")
	rows := make([]row, 11)
	for i := range 3 {
		rows[6+i] = minus(e.rows[i], fg.rows[i])
	}
	fgo := &block{"o onto fg, by w6", fg.rows, w6, 0, func(j int) *value { return less(6+j, 3) }, [5]int{-2, -1, 0, 1, 2}}
	fz := &block{"z onto f, by w3", f.rows, w3, 3, func(j int) *value { return less(j, 6) }, [5]int{0, 1, -1, 2, -2}}
	sideBySide(fgo, fz)

	// The blocks q, y, h and d go row by row, down the bits, so that columns are ready one after the other.
	copy(rows, fgo.rows)
	last := []row{{starts(9, 6, 0), through(5)}, {starts(10, 7, 1), through(3)}}
	later := func(i int) { rows[9+i] = minus(minus(last[i], fz.rows[i]), rows[6+i]) }
	columns = make(element, 11)
	column := func(k int) {
		j := below521(k)
		g.note(fmt.Sprint("column ", k))
		columns[k] = g.add(rows[k].low, g.shl(rows[j].high, 52-width521(j)))
		// The ranges cannot see that f cancels. At most twelve products are left in a row, and no limb of a is negative.
		// So without its start a low sum lies within 12·2^52 of zero, and a high sum within 12 of the row's value over
		// 2^52.
		if max(rows[k].low.products(), rows[j].high.products()) > 12 {
			fail("more than twelve products in row %d or %d", k, j)
		}
		for l := range 4 {
			most := int64(13 << 52)
			for i := range 11 {
				x := natural(a[(j-i+11)%11].ranges[l]).hi << map[bool]int{true: 1}[i > j]
				most += (x>>26 + 1) * (b[i].ranges[l].hi>>26 + 1) << (52 - width521(j))
			}
			columns[k].ranges[l] = span{start521(o, l, k) - 13<<52, start521(o, l, k) + most}
		}
	}
	down := []int{5, 1, 8, 4, 0, 7, 3, 10, 6, 2, 9}
	for n, r := range down {
		g.note(fmt.Sprintf("%c onto row %d", "qyhd"[r/3], r) +
			map[int]string{5: "", 7: ", after row 10 is begun from it", 6: ", after row 9 is begun from it"}[r])
		switch r {
		case 3, 4, 5:
			rows[r] = minus(fz.rows[r-3], fgo.rows[r-3])
		case 7:
			later(1) // before h is added
		case 6:
			later(0)
		}
		from := []int{9, 6, 3, 0}[r/3] // the limbs of b
		for j := from; j < min(from+3, 11); j++ {
			rows[r] = term(rows[r], w9(r-(j-from)), b[j])
		}
		if n > 0 {
			column(r)
		}
	}
	column(down[0])
	return columns
}

// carry521 cuts the columns back to limbs, with the raise above the bits of each.
func carry521(g *graph, c element, o offsets) element {
	e := make(element, 11)
	for _, k := range upwards521 {
		carry := g.shr(c[below521(k)], width521(below521(k)))
		g.shr(c[k], width521(k)) // before the low bits take the place of c[k]
		var raise [4]int64
		for l := range raise {
			raise[l] = o.raise[l][k] << width521(k)
		}
		var low *value
		if raise == all(0) {
			low = g.low(c[k], width521(k))
		} else {
			low = g.lowUnder(c[k], width521(k), g.constant(raise))
		}
		e[k] = g.add(low, carry)
	}
	return e
}

// twice521 has s, eta, ee and tt on stairs, H two units above s and G one above u, with larger carries.
func twice521() (t twiceOffsets) {
	steps := stairUnits521(func(k int) span { return span{0, 1<<width521(k) + 1<<15} })
	t.first.lift, t.second.lift = [4]int64{512, 1 << 13, 512, 512}, [4]int64{512, 512, 512, 1 << 14}
	for k, s := range steps {
		t.first.raise[0][k], t.first.raise[1][k], t.first.raise[3][k] = s, 1, s
		t.second.raise[0][k], t.second.raise[1][k], t.second.raise[3][k] = s, s, s+2
	}
	t.state = func(k int) (r ranges) {
		for l := range r {
			least := zero521(t.second.raise[l])[k] + t.second.lift[l] - 512
			r[l] = span{least, least + 1<<width521(k) + 1<<12 + 1<<11}
		}
		return r
	}
	t.enter = func(g *graph, x element) element { // as if it were columns
		c := make(element, 11)
		for k := range x {
			var start [4]int64
			for l := range start {
				start[l] = start521(t.second, l, k)
			}
			c[k] = g.add(x[k], g.constant(start))
		}
		return carry521(g, c, t.second)
	}
	return t
}
