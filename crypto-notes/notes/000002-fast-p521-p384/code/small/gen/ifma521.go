package main

import (
	"crypto/elliptic"
	"fmt"
	"maps"
	"slices"
)

// P-521 has eleven limbs, numbered by their exponent in the ring Z[t]/(t^11 − 2) (chapter 9).
// t = 2^379, since 11·379 ≡ 1 modulo 521, so limb k begins at bit 379k mod 521. The limb above limb k in the order of
// bits is k + 7 modulo 11, and a unit of limb k, 2^width521(k), is 1 there.
var ifma521 = &ifmaField{
	name:     "ifma521",
	prime:    elliptic.P521().Params().P,
	format:   format{[]int{0, 7, 3, 10, 6, 2, 9, 5, 1, 8, 4}, []int{0, 48, 95, 143, 190, 237, 285, 332, 379, 427, 474, 521}},
	a:        0,
	b:        11,
	fresh:    func(k int) span { return span{0, 1<<width521(k) + 1<<13} },
	loose:    func(k int) span { return span{0, 2<<width521(k) - 2} },
	multiple: multiple521,
	negation: multiple521(2),
	carrySum: func(g *graph, c element) element { return carry521(g, c, offsets{}) },
	stairs:   stairs521,
	product:  times521,
	carry:    carry521,
	needs:    "b has the stairs added.",
	gives:    "column",
	order:    upwards521,
	twice:    twice521(),
	// Lane 0 of the first two rounds has the columns of another lane taken from it, which its lift outweighs. The lifts
	// here and in twice521 are round numbers that pass the graph's checks.
	step:    [5]offsets{{lift: [4]int64{4096, 512, 512, 512}}, {lift: [4]int64{4096, 512, 512, 512}}, lifted, lifted, lifted},
	plain:   lifted,
	above:   lifted,
	hot:     true,
	spaced:  2,
	squares: true,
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

// differences521 lists what times521 makes of its second factor: {i, j, k, l} is b[i] − b[j] − b[k] + b[l]. If one were
// missing, the graph would find a factor that may be negative.
var differences521 = [][]int{{10}, {9}, {8}, {5}, {7, 10}, {6, 9}, {4, 10}, {3, 9}, {2, 8}, {1, 7}, {0, 6}, {2, 5}, {1, 4}, {0, 3},
	{2, 8, 5}, {1, 7, 4, 10}, {0, 6, 3, 9}}

// steps521 returns the units of a form of zero that keeps these from being negative, for limbs in the ranges r
// (chapter 10).
func steps521(r func(k int) span) (units [11]int64) {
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

func stairs521(r func(k int) span) []int64 { return zero521(steps521(r)) }

// astray is how far a column of a product may lie below its start: 416 units of 2^47. So lifts are 512 or more.
const astray = 13 << 52

var lifted = offsets{lift: all(512)}

// start521 is lift·p less the raise, which carry521 puts back.
func start521(o offsets, lane, k int) int64 {
	return (o.lift[lane]-o.raise[lane][k])<<width521(k) - o.lift[lane]
}

// A row has the sums of the low and of the high halves of its products.
type row struct{ low, high *value }

// spell takes sign·v apart into the values of stop, constants, and products that were added on.
func spell(v *value, sign int64, stop element, found func(v *value, sign int64)) {
	sum := !slices.Contains(stop, v) && v.mask == allLanes
	switch {
	case sum && v.op == "VPADDQ":
		spell(v.in[0], sign, stop, found)
		spell(v.in[1], sign, stop, found)
	case sum && v.op == "VPSUBQ":
		spell(v.in[0], sign, stop, found)
		spell(v.in[1], -sign, stop, found)
	case sum && (v.op == "VPMADD52LUQ" || v.op == "VPMADD52HUQ"):
		spell(v.in[0], sign, stop, found)
		found(v, sign)
	default:
		found(v, sign)
	}
}

// contents returns the constant from which a sum of halves starts, and how often it has each product.
func contents(v *value, half string) (start [4]int64, products map[[2]*value]int64) {
	products = map[[2]*value]int64{}
	spell(v, 1, nil, func(v *value, sign int64) {
		if v.op == half {
			products[[2]*value{v.in[1], v.in[2]}] += sign
			return
		}
		for l, r := range v.ranges {
			require(len(v.in) == 0 && r.lo == r.hi, "a row has more than products and constants")
			start[l] += sign * r.lo
		}
	})
	maps.DeleteFunc(products, func(_ [2]*value, sign int64) bool { return sign == 0 })
	return start, products
}

// check stops the generator unless both sums have the same products, and these add up to row r of a·b, or of the sum of
// such products if a and b have several elements in a row. It returns the starts of the sums, and how many products have
// not cancelled.
func (s row) check(r int, a, b element) (low, high [4]int64, left int64) {
	low, products := contents(s.low, "VPMADD52LUQ")
	high, again := contents(s.high, "VPMADD52HUQ")
	require(maps.Equal(products, again), "the halves of a row differ")
	var times [22][22]int64 // of a[i]·b[j]
	for p, sign := range products {
		left += max(sign, -sign)
		spell(p[0], sign, a, func(x *value, sign int64) {
			spell(p[1], sign, b, func(y *value, sign int64) { times[slices.Index(a, x)][slices.Index(b, y)] += sign })
		})
	}
	for i := range a {
		for j := range b {
			want := oneIf(i%11+j%11 == r) + 2*oneIf(i%11+j%11 == 11+r)
			require(times[i][j] == int64(want*oneIf(i/11 == j/11)), "the blocks do not add up to a row")
		}
	}
	return low, high, left
}

// times521 returns the columns of a·b. Row r is the sum of w(r − j)·b[j], where w(i) is a[i], or 2·a[11 + i] below zero.
// This Toeplitz matrix is cut twice, into nine blocks of three limbs by three (chapter 10). Row i of a block is the sum
// of left(at + i − j)·right(j) over j < 3, for the sums of diagonals w3(i) = w(i) + w(i − 3), w6(i) = w(i) + w(i − 6) and
// w9(i) = w6(i) + w6(i − 3), and with b[11] = 0:
//
//	   left at  right(j)                   left at  right(j)                              left at  right(j)
//	F  w3   0   b[3 + j] − b[9 + j]     G  w    0   b[j] − b[6 + j] − b[3 + j] + b[9 + j]  Q  w9   0   b[9 + j]
//	E  w6   6   b[j] − b[3 + j]         O  w6   0   b[6 + j] − b[9 + j]                    Y  w9   3   b[6 + j]
//	Z  w3   3   b[j] − b[6 + j]         D  w9   9   b[j]                                   H  w9   6   b[3 + j]
//
// Rows 0 to 2 are F + G + O + Q, rows 3 to 5 Z + Y − G − O, rows 6 to 8 E + H − F − G, rows 9 and 10 D + G − E − Z.
// row.check holds the graph against the definition of a row. If as and bs have two elements in a row, the two products
// go into the same sums.
func times521(g *graph, as, bs element, o offsets) (columns element) {
	if slices.Equal(as, bs) {
		return square521(g, as, o)
	}
	var a, b element
	pairs := func(write func()) {
		for i := 0; i < len(as); i += 11 {
			a, b = as[i:i+11], bs[i:i+11]
			write()
		}
	}
	wrapped := func(name string, diagonal func(i int) *value) func(i int) *value { // below zero, twice that of 11 + i
		return func(i int) *value {
			if i < 0 {
				return g.add(diagonal(11+i).as("%s(%d)", name, 11+i), diagonal(11+i)).as("%s(%d)", name, i)
			}
			return diagonal(i).as("%s(%d)", name, i)
		}
	}
	w := wrapped("w", func(i int) *value { return a[i] })
	w3 := func(i int) *value { return g.add(w(i), w(i-3)).as("w3(%d)", i) }
	w6 := wrapped("w6", func(i int) *value { return g.add(w(i), w(i-6)) })
	w9 := wrapped("w9", func(i int) *value { return g.add(w6(i), w6(i-3)) })
	less := func(j, d int) *value { // b[j] − b[j + d], where b[11] = 0
		if j+d < 11 {
			return g.sub(b[j], b[j+d]).as("b%d-b%d", j, j+d)
		}
		return b[j]
	}

	// term adds left·right to a row. A block is added to the rows that it is given, diagonal by diagonal; the orders were
	// picked by timing. FG holds F + G, and so on.
	called := func(name string, i int, s row) row {
		return row{s.low.as("low %s%d", name, i), s.high.as("high %s%d", name, i)}
	}
	term := func(s row, left, right *value) row {
		return row{g.mulLow(s.low, left, right), g.mulHigh(s.high, left, right)}
	}
	type block struct {
		name  string
		rows  []row
		left  func(i int) *value
		at    int
		right func(j int) *value
		order [5]int
	}
	sideBySide := func(list ...*block) {
		pairs(func() {
			for n := range 5 {
				for _, x := range list {
					for i := range x.rows {
						if j := i - x.order[n]; 0 <= j && j < 3 {
							x.rows[i] = called(x.name, i, term(x.rows[i], x.left(x.at+x.order[n]), x.right(j)))
						}
					}
				}
			}
		})
	}
	minus := func(x, y row) row { return row{g.sub(x.low, y.low), g.sub(x.high, y.high)} }

	// Sums begin with what the rows have to start from. A sum that is subtracted takes its start along, so that start is
	// added again. In rows 3 to 5, FZ − FGO, the starts cancel: these rows get theirs through the high sums of rows 7 to
	// 9, which are moved up by five bits and added to them.
	starts := func(rows ...int) *value {
		var x [4]int64
		for l := range x {
			for _, r := range rows {
				x[l] += start521(o, l, r)
			}
		}
		return g.seed(x).as("starts of rows %s", listed(rows))
	}
	through := func(r int) *value {
		var x [4]int64
		for l := range x {
			if x[l] = start521(o, l, r) >> 5; x[l]<<5 != start521(o, l, r) {
				panic("a lift is not a multiple of 32")
			}
		}
		return g.seed(x).as("start of row %d, over 32", r)
	}
	F := &block{"F", []row{{starts(0), g.zero()}, {starts(1), g.zero()}, {starts(2), g.zero()}}, w3, 0,
		func(j int) *value { return less(3+j, 6) }, [5]int{-1, 1, 0, -2, 2}}
	E := &block{"E", []row{{starts(6, 0), g.zero()}, {starts(7, 1), through(3)}, {starts(8, 2), through(4)}}, w6, 6,
		func(j int) *value { return less(j, 3) }, [5]int{2, 1, 0, -1, -2}}
	g.note = "blocks F and E"
	sideBySide(F, E)
	FG := &block{"FG", slices.Clone(F.rows), w, 0, func(j int) *value {
		return g.sub(less(j, 6), less(3+j, 6)).as("%s", []string{"b0-b6-b3+b9", "b1-b7-b4+b10", "b2-b8-b5"}[j])
	}, [5]int{-2, -1, 0, 1, 2}}
	g.note = "G"
	sideBySide(FG)
	rows := make([]row, 11)
	for i := range 3 {
		rows[6+i] = called("row ", 6+i, minus(E.rows[i], FG.rows[i]))
	}
	FGO := &block{"FGO", FG.rows, w6, 0, func(j int) *value { return less(6+j, 3) }, [5]int{-2, -1, 0, 1, 2}}
	FZ := &block{"FZ", F.rows, w3, 3, func(j int) *value { return less(j, 6) }, [5]int{0, 1, -1, 2, -2}}
	g.note = "O and Z"
	sideBySide(FGO, FZ)

	// The blocks Q, Y, H and D go row by row, up the bits, so that columns are ready one after the other.
	copy(rows, FGO.rows)
	last := []row{{starts(9, 6, 0), through(5)}, {starts(10, 7, 1), through(3)}}
	later := func(i int) { rows[9+i] = called("row ", 9+i, minus(minus(last[i], FZ.rows[i]), rows[6+i])) }
	columns = make(element, 11)
	column := func(k int) {
		j := below521(k) // 2^52 in row j is 2^shift units of limb j, so 2^shift in row k
		// The ranges of the graph do not see that products cancel. Without starts, row r has the value
		// R = Σ w(r − i)·b[i] ≥ 0, and R = low + 2^52·high. If n products are left in it, low lies within n·2^52 of zero, and
		// high within n of R/2^52.
		shift := 52 - width521(j)
		low, _, inLow := rows[k].check(k, as, bs)
		_, high, inHigh := rows[j].check(j, as, bs)
		astray := astray * int64(len(as)/11)
		require(inLow<<52+inHigh<<shift <= astray, "too many products in a row")
		columns[k] = argued(g.add(rows[k].low, g.shl(rows[j].high, shift)).as("column %d", k), func(l int) span {
			start, most := low[l]+high[l]<<shift, astray
			require(start == start521(o, l, k), "the seeds do not add up to the start")
			pairs(func() {
				for i := range 11 {
					x := natural(a[(j-i+11)%11].ranges[l]).hi << oneIf(i > j)
					y := natural(b[i].ranges[l]).hi // x and y are below 2^53, so nothing overflows here
					most = checkedAdd(most, (x>>26+1)*(y>>26+1)<<shift)
				}
			})
			return plus(span{start, start}, span{-astray, most})
		})
	}
	up := []int{5, 1, 8, 4, 0, 7, 3, 10, 6, 2, 9}
	for n, r := range up {
		g.note = fmt.Sprint("row ", r)
		switch r {
		case 3, 4, 5:
			rows[r] = called("row ", r, minus(FZ.rows[r-3], FGO.rows[r-3]))
		case 7:
			later(1) // before H is added
		case 6:
			later(0)
		}
		from := []int{9, 6, 3, 0}[r/3] // the limbs of b
		pairs(func() {
			for j := from; j < min(from+3, 11); j++ {
				rows[r] = called("row ", r, term(rows[r], w9(r-(j-from)), b[j]))
			}
		})
		if n > 0 {
			column(r)
		}
	}
	column(up[0])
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
		if o.seeds {
			low = g.lowUnder(c[k], width521(k), g.seed(raise))
		} else if raise == all(0) {
			low = g.low(c[k], width521(k))
		} else {
			low = g.lowUnder(c[k], width521(k), g.constant(raise))
		}
		e[k] = g.add(low, carry).as("limb %d", k)
	}
	return e
}

// twice521 has s, eta, ee and tt raised as by stairs521, H two units above s and G one above u, with larger lifts, so
// that H − s − t and G − u are not negative. A lift comes out as a carry of its size, so limbs, their raise aside, lie
// less than 2^15 above a unit.
func twice521() (t twiceOffsets) {
	steps := steps521(func(k int) span { return span{0, 1<<width521(k) + 1<<15} })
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
	t.enter = func(g *graph, x element, lanes [4]int) element { // as if it were columns
		var o offsets
		for l, from := range lanes {
			o.raise[l], o.lift[l] = t.second.raise[from], t.second.lift[from]
		}
		c := make(element, 11)
		for k := range x {
			var start [4]int64
			for l := range start {
				start[l] = start521(o, l, k)
			}
			c[k] = g.add(x[k], g.constant(start).as("the start"))
		}
		return carry521(g, c, o)
	}
	return t
}
