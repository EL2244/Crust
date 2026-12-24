package fastp

import (
	"slices"
	"sync"
)

// This file is the group law, written once for both curves on runs of field elements. A point (x, y) at scale F ("over
// F") is stored as (X, Y) = (x·F², 2y·F³): the second coordinate is always doubled. Points over one F are affine points
// of an isomorphic curve, and the chord formula, which reads no coefficient, adds them there (chapter 3).
//
// A multiple of P is read from a comb, tables of sums of the teeth [2^(columns·v)]P:
//
//	newComb, seen   make the tables: teeth (enter, double, leave), common, entries
//	sum, sumOnce    use them: columns (digits, pick or scan, then level by level to one point a column), join
//	level           adds many pairs of points at once, for entries and for columns
//
// No function here branches on the value of an element, but point and, for public points, the inversion in affine.

// cofactors takes the h[i] with the same i modulo q.n as a group. It sets q to the products of the groups, and l[i] to
// the product of the others in the group of h[i], in 3m − 5 multiplications for m ≥ 2 elements: Montgomery's trick
// without its inversion (chapter 3).
func (f frame) cofactors(l, q, h vec) {
	k := h.n / (2 * q.n) * q.n
	rest := h.n - k // the elements from k to rest are left over
	lo, hi := h.slice(0, k), h.slice(rest, h.n)
	if h.n == 2*q.n {
		f.mul(q, lo, hi)
		f.mov(l.slice(0, k), hi)
		f.mov(l.slice(k, h.n), lo)
		return
	}
	pairs, others := f.take(rest), f.take(rest)
	f.mul(pairs.slice(0, k), lo, hi)
	f.mov(pairs.slice(k, rest), h.slice(k, rest))
	f.cofactors(others, q, pairs)
	f.mul(l.slice(0, k), others.slice(0, k), hi)
	f.mov(l.slice(k, rest), others.slice(k, rest))
	f.mul(l.slice(rest, h.n), others.slice(0, k), lo)
}

// common brings the points (x[i], y[i]), each over its z[i], over the product F, and sets powers = (F², F³).
func (f frame) common(x, y, z, powers vec) {
	l, t := f.take(z.n), f.take(z.n)
	f.cofactors(l, powers.elem(1), z)
	f.sqr(powers.elem(0), powers.elem(1))
	f.mul(powers.elem(1), powers.elem(1), powers.elem(0))
	f.sqr(t, l)
	f.mul(x, x, t)
	f.mul(t, t, l)
	f.mul(y, y, t)
}

// level adds the points P2[i] = (x2[i], y2[i]) to P1[i] = (x1[i], y1[i]), and uses up x2 and y2. If x1 and y1 are twice
// as long as x2, their second halves get the differences P1[i] − P2[i]. The pairs with the same i modulo g are a group: if
// its points are over F, its sums are over F·D, and D is zero if a pair has equal x. Further points (zx[i], zy[i]) of
// the groups, or powers (F², F³), are brought over F·D too. With Q the product of the group's differences h = x1 − x2
// and l = Q/h, this is the chord from its midpoint (chapter 3, sum and tree-4):
//
//	D = 2Q   W = D²   C = W·Q   m = (y2 − y1)·l   s = W·(x1 + x2)
//	X = m² − s        Y = m·(2X − s) − C·(y1 + y2)
//
// It returns the groups' D, in elements that f will hand out again. If own is not empty, each pair is a group, over its
// own[i]. Then all sums come over the product F of the 2h·own[i], with Q = h·l for l = F/(2h·own[i]), and own[0] is set
// to F. Multiplications by W and C, and squarings, are laid out to take one call each.
func (f frame) level(x1, y1, x2, y2, zx, zy, own vec, g int) (d vec) {
	k, n, e := x2.n, x1.n, zx.n
	roots, byW, byC := f.take(n+g), f.take(k+g+e), f.take(n+e)
	m, d := roots.slice(0, n), roots.slice(n, n+g)
	s, q, zw := byW.slice(0, k), byW.slice(k, k+g), byW.slice(k+g, k+g+e)
	r, zc := byC.slice(0, n), byC.slice(n, n+e)
	f.add(s, x1.slice(0, k), x2)
	f.add(r.slice(0, k), y1.slice(0, k), y2)
	f.sub(m.slice(0, k), y2, y1.slice(0, k))
	if n > k { // the same for −P2
		f.sub(r.slice(k, n), y1.slice(0, k), y2)
		f.mov(m.slice(k, n), zero)
		f.sub(m.slice(k, n), m.slice(k, n), r.slice(0, k))
	}
	f.mov(zw, zx)
	f.add(zc, zy, zy) // D³ = 2C
	h, l := x2, y2
	f.sub(h, x1.slice(0, k), x2)
	switch {
	case own.n > 0:
		f.mul(own, own, h)
		f.add(own, own, own)
		f.cofactors(l, d.elem(0), own)
		f.mov(own.elem(0), d.elem(0))
		f.mul(q, h, l)
		f.mul(m, m, l)
	case k > g:
		f.cofactors(l, q, h)
		f.mul(m, m, l)
	default:
		f.mov(q, h)
	}
	squares := f.take(n + g)
	mm, w := squares.slice(0, n), squares.slice(n, n+g)
	f.add(d, q, q)
	f.sqr(squares, roots)
	f.mul(byW, byW, w)
	f.mul(byC, byC, q) // q holds C now
	for i := 0; i < n; i += k {
		f.sub(x1.slice(i, i+k), mm.slice(i, i+k), s)
		f.sub(mm.slice(i, i+k), x1.slice(i, i+k), s)
	}
	f.add(mm, mm, x1)
	f.mul(m, m, mm)
	f.sub(y1, m, r)
	f.mov(zx, zw)
	f.mov(zy, zc)
	return d
}

// double doubles a point n times in the slope plane (chapter 2, plane-dbl-w-4m4s). The state is (σ, η, t, H) with
// H = e + t + σ, the second four of the 16 elements of q; a step is two rounds of four multiplications:
//
//	w = H − σ   e = w − t   G = σ·e   F = G − w²
//	σ' = G·e²   η' = η·F    t' = F²   H' = t²·F
func (f frame) double(q vec, n int) {
	if own := chainsOf(f.field); own != nil {
		own.double(q, n)
		return
	}
	σ, η, t, h := q.elem(4), q.elem(5), q.elem(6), q.elem(7)
	w, e, g := q.elem(0), q.elem(1), q.elem(2)
	for range n {
		f.sub(w, h, σ)
		f.sub(e, w, t)
		f.mul(g, σ, e)
		f.sqr(q.slice(0, 2), q.slice(0, 2))
		f.sqr(t, t)
		f.mul(σ, g, e)
		f.sub(g, g, w)
		f.mul(h, t, g)
		f.mul(η, η, g)
		f.sqr(t, g)
	}
}

// enter sets the state q of double for the point stored as (x, y) over 1, with a = −3 (plane-entry-affine-5m6s). As the
// order is a large prime, η and σ are not zero, here or after double.
//
//	L = 3x² − 3   g = y²   D = 3g·x − L²   r = 2L·D − g²
//	σ = D³   η = y·r   t = r²   H = g²·r
func (f frame) enter(q, x, y vec) {
	a, b := q.slice(8, 12), q.slice(12, 16) // factors, for multiplications side by side
	f.mov(a.elem(0), x)
	f.mov(a.elem(1), y)
	f.sqr(a.slice(0, 2), a.slice(0, 2))
	f.sub(b.elem(0), a.elem(0), one)
	f.add(a.elem(0), b.elem(0), b.elem(0))
	f.add(a.elem(0), a.elem(0), b.elem(0))
	f.mov(a.elem(2), a.elem(1))
	f.mov(b.slice(0, 2), a.slice(0, 2))
	f.add(b.elem(2), x, x)
	f.add(b.elem(2), b.elem(2), x)
	l, gg, d := a.elem(0), q.elem(1), a.elem(1)
	f.mul(q.slice(0, 3), a.slice(0, 3), b.slice(0, 3)) // L², g², 3g·x
	f.sub(d, q.elem(2), q.elem(0))
	f.mov(b.elem(0), d)
	f.mul(q.slice(2, 4), a.slice(0, 2), b.elem(0)) // L·D, D²
	f.add(l, q.elem(2), q.elem(2))
	f.sub(a.elem(2), l, gg)
	f.mov(b.slice(1, 4), a.elem(2))
	f.mov(a.elem(0), q.elem(3))
	f.mov(a.elem(1), y)
	f.mov(a.elem(3), gg)
	f.mul(q.slice(4, 8), a, b)
}

// leave replaces the states (t, σ, η, H) in (x, y, z, s) by their points (x, y) over z (plane-exit-point-7m4s).
//
//	l = H + t   v = σ·t   a = 3(l² + 4v)   b = 216v·H
//	z = 216η³·σ   x = a·(a² − l·b)   y = b·z²
func (f frame) leave(x, y, z, s, three, c216 vec) {
	ls := f.take(x.n)
	f.add(ls, s, x)
	f.mul(x, x, y)
	f.mul(y, y, z)
	f.sqr(z, z)
	f.mul(z, z, y)
	f.mul(z, z, c216)
	f.mul(y, s, x)
	f.mul(y, y, c216)
	f.add(x, x, x)
	f.add(x, x, x)
	f.sqr(s, ls)
	f.add(x, x, s)
	f.mul(x, x, three)
	f.mul(ls, ls, y)
	f.sqr(s, x)
	f.sub(s, s, ls)
	f.mul(x, x, s)
	f.sqr(s, z)
	f.mul(y, y, s)
}

// teeth sets (x[v], y[v]) over z[v] to [2^(step·v)]P but for the last v, which gets 2P. P is (x[0], y[0]) over 1.
func (f frame) teeth(x, y, z vec, step int) {
	q, k, s := f.take(16), f.take(2), f.take(x.n)
	f.set(k.at, words{3})
	f.set(k.at+1, words{216})
	f.enter(q, x.elem(0), y.elem(0))
	keep := func(v int) {
		f.mov(y.elem(v), q.elem(4))
		f.mov(z.elem(v), q.elem(5))
		f.mov(x.elem(v), q.elem(6))
		f.mov(s.elem(v), q.elem(7))
	}
	keep(0)
	f.double(q, 1)
	keep(x.n - 1)
	f.double(q, step-1)
	for v := 1; v < x.n-2; v++ {
		keep(v)
		f.double(q, step)
	}
	keep(x.n - 2)
	f.leave(x, y, z, s, k.elem(0), k.elem(1))
}

// A comb holds the tables of a point P (chapter 5). The scalar is a sum of ±2^i over the places
// i < columns·teeth. Place columns·v + j belongs to tooth v and column j, and the teeth are dealt to the tables in
// order. A table of t teeth holds column 0 for every choice of signs with its top tooth positive.
type comb struct {
	*shape
	tables [][]uint64
	entry  int      // words in an entry of a public table, for touch
	head   []uint64 // of a point that is kept, see head: the start and the powers, as two entries for pick
}

// Every sum finds in head the point 2P = (X, Y) from which it starts, and (F², F³) for the F over which that point and
// the tables lie.
var head = vec{2, 4}

type shape struct {
	columns, teeth, count int
	offset, started       words        // (2^places − 1 − n)/2, and that less 2^columns for the start's share
	secret, once          bool         // secret scalars; a point seen once, which has one table
	work                  sync.Pool    // of *work
	base                  func() *comb // of G
}

// first returns the lowest tooth of table m.
func (s *shape) first(m int) int { return m * s.teeth / s.count }

// point sets one, and (x, y) to the point q in SEC 1's uncompressed form, over 1. It says whether q is on the curve.
func (c *curve) point(f frame, x, y vec, q []byte) bool {
	if len(q) != 1+2*c.size || q[0] != 4 {
		return false
	}
	var wx, wy, t words
	if t.sub(wx.setBytes(q[1:1+c.size]), &c.p.m)&t.sub(wy.setBytes(q[1+c.size:]), &c.p.m) == 0 {
		return false
	}
	squares, k := f.take(2), f.take(2)
	f.set(one.at, words{1})
	f.set(x.at, wx)
	f.set(y.at, wy)
	f.set(k.at, words{3})
	f.set(k.at+1, c.b)
	f.mov(squares.elem(0), x)
	f.mov(squares.elem(1), y)
	f.sqr(squares, squares)
	f.sub(squares, squares, k)
	f.mul(squares.elem(0), squares.elem(0), x)
	f.add(y, y, y)
	wx, wy = f.get(squares.at), f.get(squares.at+1)
	t.sub(&wx, &wy)
	return t.isZero() == 1 // x³ − 3x = y² − b
}

// newComb makes the tables of a point q that is kept, which has to be on the curve. With a factor, which is not
// zero, the entries are at that scale. The work is done in the portable field, whose workspace can be of any size.
func (c *curve) newComb(s *shape, q []byte, factor *words) *comb {
	f, to := frame{c.scratch.Get().(field), head.at + head.n}, s.work.Get().(*work)
	defer c.scratch.Put(f.field)
	defer s.work.Put(to)
	tx, ty, tz, powers := f.take(s.teeth+1), f.take(s.teeth+1), f.take(s.teeth+1), head.slice(2, 4)
	if !c.point(f, tx.elem(0), ty.elem(0), q) {
		panic("fastp: internal error: the point is not on the curve")
	}
	f.teeth(tx, ty, tz, s.columns)
	f.common(tx, ty, tz, powers)
	c.affine(f.field, tx, ty, powers, true)
	f.mov(powers, one)
	if factor != nil {
		f.set(powers.at+1, *factor)
		f.sqr(powers.elem(0), powers.elem(1))
		f.mul(powers.elem(1), powers.elem(1), powers.elem(0))
	}
	f.mul(head.elem(0), tx.elem(s.teeth), powers.elem(0))
	f.mul(head.elem(1), ty.elem(s.teeth), powers.elem(1))
	cb := &comb{shape: s}
	to.set(2, f.get(head.at))
	to.set(4, f.get(head.at+1))
	to.set(3, f.get(head.at+2))
	to.set(5, f.get(head.at+3))
	cb.head = to.table(nil, vec{2, 2}, vec{4, 2}, []uint16{0, 1}, false)
	for m := range s.count {
		from, end := s.first(m), s.first(m+1)
		cb.tables = append(cb.tables, c.table(f, to.field, tx.slice(from, end), ty.slice(from, end), powers, s.secret))
	}
	cb.entry = len(cb.tables[0]) >> (s.first(1) - 1)
	return cb
}

// seen is newComb for a point that is seen once (chapter 4), and says whether it is on the curve. The comb is w.once, and
// serves the next sum in w. The points keep their denominator, which the factor joins as that of one more point.
func (c *curve) seen(w *work, q []byte, factor *words) bool {
	s := w.once.shape
	f, n := frame{w.field, head.at + head.n}, s.teeth+1
	tx, ty, tz, powers := f.take(n+1), f.take(n+1), f.take(n+1), head.slice(2, 4)
	if !c.point(f, tx.elem(0), ty.elem(0), q) {
		return false
	}
	f.teeth(tx.slice(0, n), ty.slice(0, n), tz.slice(0, n), s.columns)
	f.mov(tx.elem(n), zero)
	f.mov(ty.elem(n), zero)
	f.set(tz.at+n, *factor)
	f.common(tx, ty, tz, powers)
	f.mov(tx.elem(n), powers.elem(0))
	f.mov(ty.elem(n), powers.elem(1))
	ex, ey := f.entries(tx, ty, s.teeth)
	n = ex.n - 2
	f.mov(head.elem(0), ex.elem(n))
	f.mov(head.elem(1), ey.elem(n))
	f.mov(head.elem(2), ex.elem(n+1))
	f.mov(head.elem(3), ey.elem(n+1))
	f.table(w.once.tables[0], ex.slice(0, n), ey.slice(0, n), order(s.teeth), s.secret)
	return true
}

// table makes a table of a point that is kept, in the layout of the field to, from affine teeth. Its entries are over
// the F of powers = (F², F³).
func (c *curve) table(f frame, to field, tx, ty, powers vec, secret bool) []uint64 {
	t := tx.n
	x, y, z := f.take(t+1), f.take(t+1), f.take(2)
	f.mov(x.slice(0, t), tx)
	f.mov(y.slice(0, t), ty)
	f.mov(x.elem(t), one)
	f.mov(y.elem(t), one)
	x, y = f.entries(x, y, t)
	n := x.n - 1
	f.mov(z.elem(0), x.elem(n))
	f.mov(z.elem(1), y.elem(n))
	x, y = x.slice(0, n), y.slice(0, n)
	c.affine(f.field, x, y, z, true)
	f.mul(x, x, powers.elem(0))
	f.mul(y, y, powers.elem(1))
	for i := range n {
		to.set(2+i, f.get(x.at+i))
		to.set(2+n+i, f.get(y.at+i))
	}
	return to.table(nil, vec{2, n}, vec{2 + n, n}, order(t), secret)
}

// entries returns the points T[t−1] ± T[t−2] ± … ± T[0] for the first t points T of (x, y), in elements that f will hand
// out again, and behind them the other points of (x, y), or powers, over the new denominator. Each tooth begins as a
// table of its own. A round joins neighbours: of U on the upper teeth and V on the lower it makes U[i] + V[j] at
// i·|V| + j, and then the differences.
func (f frame) entries(x, y vec, t int) (vec, vec) {
	var room [16]int
	sizes := room[:t]
	for i := range sizes {
		sizes[i] = 1
	}
	for len(sizes) > 1 {
		pairs, used, k := len(sizes)/2, 0, 0
		for p := range pairs {
			used, k = used+sizes[2*p]+sizes[2*p+1], k+sizes[2*p]*sizes[2*p+1]
		}
		rest := x.n - used
		nx, ny := f.take(2*k+rest), f.take(2*k+rest)
		g := f
		ux, uy, vx, vy := nx.slice(0, 2*k), ny.slice(0, 2*k), g.take(k), g.take(k)
		if pairs > 1 {
			ux, uy = g.take(2*k), g.take(2*k)
		}
		for p, from, at := 0, 0, 0; p < pairs; p++ {
			v, u := sizes[2*p], sizes[2*p+1]
			for i := range u {
				f.mov(ux.slice(at, at+v), x.elem(from+v+i))
				f.mov(uy.slice(at, at+v), y.elem(from+v+i))
				f.mov(vx.slice(at, at+v), x.slice(from, from+v))
				f.mov(vy.slice(at, at+v), y.slice(from, from+v))
				at += v
			}
			from += u + v
		}
		f.mov(nx.slice(2*k, nx.n), x.slice(used, x.n))
		f.mov(ny.slice(2*k, ny.n), y.slice(used, y.n))
		g.level(ux, uy, vx, vy, nx.slice(2*k, nx.n), ny.slice(2*k, ny.n), vec{}, 1)
		for p, at := 0, 0; p < pairs; p++ {
			n := sizes[2*p] * sizes[2*p+1]
			for half := 0; half < 2 && pairs > 1; half++ {
				f.mov(nx.slice(2*at+half*n, 2*at+half*n+n), ux.slice(half*k+at, half*k+at+n))
				f.mov(ny.slice(2*at+half*n, 2*at+half*n+n), uy.slice(half*k+at, half*k+at+n))
			}
			sizes[p], at = 2*n, at+n
		}
		sizes = sizes[:pairs+copy(sizes[pairs:], sizes[2*pairs:])]
		x, y = nx, ny
	}
	return x, y
}

// order returns the index of each point that entries makes of t teeth: bit j is set for +T[j].
func order(t int) []uint16 { return orders()[t] }

var orders = sync.OnceValue(func() (all [12][]uint16) {
	for t := 1; t < len(all); t++ {
		tables := slices.Repeat([][]uint16{{0}}, t)
		for len(tables) > 1 {
			pairs := len(tables) / 2
			for p := range pairs {
				var sums, differences []uint16
				v, u := tables[2*p], tables[2*p+1]
				for _, i := range u {
					for _, j := range v {
						size := uint16(len(v))
						sums, differences = append(sums, 2*size*i+size+j), append(differences, 2*size*i+size-1-j)
					}
				}
				tables[p] = append(sums, differences...)
			}
			tables = append(tables[:pairs], tables[2*pairs:]...)
		}
		all[t] = tables[0]
	}
	return all
})

// affine brings the points (x[i], y[i]) over F, with powers = (F², F³), over 1.
func (c *curve) affine(f field, x, y, powers vec, public bool) {
	inv := f.get(powers.at + 1)
	f.set(powers.at+1, c.p.inverse(&inv, public))         // 1/F³
	f.mul(powers.elem(0), powers.elem(0), powers.elem(1)) // 1/F
	f.sqr(powers.elem(0), powers.elem(0))
	f.mul(x, x, powers.elem(0))
	f.mul(y, y, powers.elem(1))
}

// digits writes the digits of 2k − n for table m, one a column, in the form that pick and scan take. The signs are the
// bits of u = k + offset. Secret digits have to carry mark.
func (s *shape) digits(d []uint16, u *words, m int, marked bool) {
	const ones = 0x1_0001_0001_0001 // four columns at a time, in 16 bits each
	lo, top := s.first(m), s.first(m+1)-1
	high, marks := uint(top-lo)%16, uint64(0)
	if marked {
		marks = mark * ones
	}
	for j := 0; j < len(d); j += 4 {
		var signs uint64
		for v := top; v >= lo; v-- {
			place := uint(s.columns*v + j)
			tooth := u[place/64] >> (place % 64)
			if place%64 > 60 {
				tooth |= u[min(place/64+1, 8)] << (-place % 64)
			}
			signs = signs<<1 | ((tooth&15)*0x2000_4000_8001)&ones // bit i to bit 16i
		}
		minus := ones &^ (signs >> high) // 1 where the top tooth is negative: complement the index and negate
		four := (signs&^(ones<<high)^(minus<<high-minus))<<1 | minus | marks
		for i := range min(4, len(d)-j) {
			d[j+i] = uint16(four >> (16 * i))
		}
	}
}

// mark is the tag bit of secret digits. Without it four small digits in a word could pass for an address, which Apple's
// M2 would load from.
const mark = 1 << 15

// A work is the memory for a sum, and for a nonce.
type work struct {
	field
	digits  [256]uint16
	touched uint64 // what touch returns, so that its loads stay
	once    comb   // of a point seen once, if the shape is for such
	generator
}

// pick is never called. It hides the field's pick, so that a *work is not a field, and cannot be passed by mistake where
// w.field is meant.
func (*work) pick() {}

// A side is a comb with the signs of a scalar.
type side struct {
	*comb
	u *words
}

// touch reads from the entries of t that pick will read. A short loop has many cache misses in flight.
func touch(t []uint64, digits []uint16, entry int) (sum uint64) {
	for _, d := range digits {
		e := t[entry*int(d>>1):][:entry]
		sum += e[0] + e[len(e)/2] + e[len(e)-1]
	}
	return sum
}

// columns reads the entries that the signs select, a row for each table, and adds each column as a tree, on one
// denominator a level. The sums are brought over one F, with powers = (F², F³). The combs have one shape, and the signs
// are zero afterwards. b is absent for secret scalars and in sumOnce. join may write just before xs and just behind ys.
func (f *frame) columns(w *work, digits []uint16, a, b side) (xs, ys, powers vec) {
	c, rows, secret := a.columns, a.count, a.secret
	if b.comb != nil {
		rows *= 2
	}
	powers = f.take(2)
	f.take(1)
	xs, ys = f.take(c*rows), f.take(c*rows+1)
	sides := [2]side{a, b}
	for i := range rows {
		s := &sides[i/a.count]
		s.digits(digits[i*c:i*c+c], s.u, i%a.count, secret)
	}
	*a.u = words{} // out of the reach of Granite Rapids' prefetcher
	for i := range rows {
		if s := &sides[i/a.count]; !secret {
			*s.u = words{}
			w.touched += touch(s.tables[i%a.count], digits[i*c:i*c+c], s.entry)
		}
	}
	for i := range rows {
		s := &sides[i/a.count]
		x, y, t, d := xs.slice(i*c, i*c+c), ys.slice(i*c, i*c+c), s.tables[i%a.count], digits[i*c:i*c+c]
		if secret {
			f.scan(x, y, t, d)
		} else {
			f.pick(x, y, t, d)
		}
	}
	f.mov(powers, one)
	if rows > 1 {
		g := *f
		zs := g.take(c)
		g.mov(zs, one)
		for n := rows; n > 2; n -= n / 2 { // of an odd number, the row in the middle waits
			k, o := n/2*c, (n-n/2)*c
			d := g.level(xs.slice(0, k), ys.slice(0, k), xs.slice(o, o+k), ys.slice(o, o+k), xs.slice(k, o), ys.slice(k, o), vec{}, c)
			g.mul(zs, zs, d)
		}
		g.level(xs.slice(0, c), ys.slice(0, c), xs.slice(c, 2*c), ys.slice(c, 2*c), vec{}, vec{}, zs, c)
		g.sqr(powers.elem(0), zs.elem(0))
		g.mul(powers.elem(1), powers.elem(0), zs.elem(0))
	}
	return xs.slice(0, c), ys.slice(0, c), powers
}

// The digits of the first two entries of a table.
var entries01 = []uint16{0, 2}

// begin opens a sum that starts from cb, with R = (X, Y, F², F³) in r.
func (w *work) begin(cb *comb) (f frame, r vec) {
	f = frame{w.field, head.at + head.n}
	if !cb.once {
		f.set(one.at, words{1})
		f.pick(head.elem(0), head.elem(1), cb.head, entries01[:1])
		f.pick(head.elem(2), head.elem(3), cb.head, entries01[1:])
	}
	r = f.take(4)
	f.mov(r.slice(0, 2), head.slice(0, 2))
	f.mov(r.slice(2, 4), one)
	return f, r
}

// sum adds the columns T of one or two sides by R ← 2R + T, from the start of a on. The result (x, y) is over F,
// with powers = (F², F³). The tables of both sides are over one denominator.
//
// F is zero if an addition in a column meets equal x-coordinates, or if R = T or 2R + T = 0 in a step. For one point and
// 0 < k < n none of these happens (chapter 6; Lean: product_spec). Take points as integers, multiples of P, and let a
// column be at most n − 3 in size (TestShapes).
//
//   - In a column the operands are sums of ±2^i over different places i, so their sum and difference are not 0, and
//     smaller than n.
//   - 2R + T is odd. In size it is a weighted mean of 2k − n and of columns, so it is smaller than n.
//   - R − T is 2 − T in the first step, odd and smaller than n. Later it is even and smaller than 2n, so as a multiple
//     of n it would have to be 0. But by the start the lowest tooth has a weight from 1 to 1.5·2^columns in it, and all
//     other teeth have even ones, so it is not 0 modulo 2^(columns+1).
//
// For two points a zero needs a relation a·P + b·Q = 0. By the above a or b is not 0 modulo n: it is that of the side with
// the start, of either side in a column, and of the key in the last step of a verification, where r ≠ 0. So the relation
// gives the logarithm of one point to the other (Lean: verify_spec, verifyOnce_spec).
//
// Inlined by a profile, it would lengthen the steps of secretSum.
//
//go:noinline
func sum(w *work, a, b side) (x, y, powers vec) {
	f, r := w.begin(a.comb)
	xs, ys, powers := f.columns(w, w.digits[:], a, b)
	if a.count > 1 || b.comb != nil {
		f.mul(r.slice(0, 2), r.slice(0, 2), powers)
	}
	f.join(r, xs, ys)
	f.mul(powers, powers, head.slice(2, 4))
	f.mul(powers, powers, r.slice(2, 4))
	return r.elem(0), r.elem(1), powers
}

// sumOnce is sum for a point a seen once and the base point g, whose few columns are added to the lowest of a. What
// sum says of two points holds here too.
func sumOnce(w *work, a, g side) (x, y, powers vec) {
	f, r := w.begin(a.comb)
	c, scale := g.columns, head.slice(2, 4)
	xs, ys, _ := f.columns(w, w.digits[:a.columns], a, side{})
	gx, gy, powers := f.columns(w, w.digits[a.columns:], g, side{})
	lx, ly := xs.slice(0, c), ys.slice(0, c)
	f.mul(gx, gx, scale.elem(0))
	f.mul(gy, gy, scale.elem(1))
	f.mul(lx, lx, powers.elem(0))
	f.mul(ly, ly, powers.elem(1))
	f.level(gx, gy, lx, ly, powers.elem(0), powers.elem(1), vec{}, 1)
	f.join(r, xs.slice(c, xs.n), ys.slice(c, ys.n))
	f.mul(r.slice(0, 2), r.slice(0, 2), powers)
	f.join(r, gx, gy)
	f.mul(powers, powers, scale)
	f.mul(powers, powers, r.slice(2, 4))
	return r.elem(0), r.elem(1), powers
}

// join sets R ← 2R + T for the columns T = (xs[j], ys[j]) over 1, from the last down, and R in r = (X, Y, z, e) with
// z = F² and e = F³, by the parabola that passes through R, R and T (step-5r4). F becomes F·E, and E is zero if R = T or
// 2R = −T.
//
//	h = x·z − X    m = y·e − Y    E = m² − 4h²·(h + 3X)   d = 2Y·h
//	k = m·E + 2d·h²   j = k + 2d·h²   z' = z·E²   e' = e·E³
//	X' = x·z' + 2k·d   Y' = 2k·(2j·Y + E²) − y·e'
func (f frame) join(r, xs, ys vec) {
	if own := chainsOf(f.field); own != nil {
		f.take(1) // units read two elements behind ys
		own.join(r, xs, ys, f.take(24))
		return
	}
	f.steps(r, xs, ys)
}

func (f frame) steps(r, xs, ys vec) {
	X, Y, ze := r.elem(0), r.elem(1), r.slice(2, 4)
	hm, squares, powers, t := f.take(2), f.take(2), f.take(2), f.take(3)
	h, m, hh, E, EE, EEE := hm.elem(0), hm.elem(1), squares.elem(0), squares.elem(1), powers.elem(0), powers.elem(1)
	d, k, j := t.elem(0), t.elem(1), t.elem(2)
	for i := xs.n - 1; i >= 0; i-- {
		f.mul(h, xs.elem(i), r.elem(2))
		f.mul(m, ys.elem(i), r.elem(3))
		f.sub(hm, hm, r.slice(0, 2))
		f.sqr(squares, hm)
		f.add(hh, hh, hh)
		f.add(Y, Y, Y)
		f.mul(d, Y, h)
		f.add(k, X, X)
		f.add(k, k, X)
		f.add(k, k, h)
		f.mul(k, k, hh)
		f.add(k, k, k)
		f.sub(E, E, k)
		f.sqr(EE, E)
		f.mul(EEE, EE, E)
		f.mul(ze, ze, powers)
		f.mul(k, m, E)
		f.mul(j, d, hh)
		f.add(k, k, j)
		f.add(j, j, k)
		f.add(k, k, k)
		f.mul(j, j, Y)
		f.add(j, j, EE)
		f.mul(j, j, k)
		f.mul(d, d, k)
		f.mul(X, xs.elem(i), r.elem(2))
		f.add(X, X, d)
		f.mul(Y, ys.elem(i), r.elem(3))
		f.sub(Y, j, Y)
	}
}
