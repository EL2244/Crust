package main

import "math/bits"

// ---------- deal ----------
type Deal struct {
	name                  string
	dealers, recv, circle []int
	deg, wd               int
	n                     [2]int
}

var fields = [2]Field{FP, FQ}

func ceil(a, b int) int         { return (a + b - 1) / b }
func (d *Deal) delta(m int) int { return ceil(d.n[m], d.wd) }
func (d *Deal) seeded(i int) []int {
	pos := 0
	for k, x := range d.dealers {
		if x == i {
			pos = k
		}
	}
	var o []int
	for k := 1; k <= d.deg+1; k++ {
		o = append(o, d.circle[(pos+k)%len(d.circle)])
	}
	return o
}
func (d *Deal) handTo(i int) []int {
	var o []int
	s := d.seeded(i)
	for _, j := range d.recv {
		if j != i && !has(s, j) {
			o = append(o, j)
		}
	}
	return o
}
func (d *Deal) fld() Fld {
	return Fld{Route: Hand, Senders: d.dealers, Recv: d.handTo, Form: same(vp(d.delta(0)), vq(d.delta(1)))}
}
func (p *Party) dealStream(l string, i, j int, name string, F Field, n int) []uint64 {
	o := i
	if o == p.me {
		o = j
	}
	return Draw(XOF(l, p.rk[o], p.num(i), p.num(j), []byte(name), u64(F.M)), F.M, n)
}

// dealOut returns the entry, the dealer's own points and the secrets
func (p *Party) dealOut(d *Deal) (ent []byte, own, zero [2][]uint64) {
	if !has(d.dealers, p.me) {
		return
	}
	s := d.seeded(p.me)
	var rows [2][][]uint64
	at := func(m, x int) []uint64 {
		w := lagr(fields[m], p.pts(s), x)
		o := make([]uint64, d.delta(m))
		for k := range o {
			o[k] = dot(fields[m], w, rows[m], k)
		}
		return o
	}
	for m, F := range fields {
		for _, j := range s {
			rows[m] = append(rows[m], p.dealStream("point", p.me, j, d.name, F, d.delta(m)))
		}
		if has(d.recv, p.me) {
			own[m] = at(m, p.idx[p.me])
		} else {
			zero[m] = at(m, 0)
		}
	}
	for _, j := range d.handTo(p.me) {
		for m, F := range fields {
			v := at(m, p.idx[j])
			pad := p.dealStream("deal", p.me, j, d.name, F, len(v))
			for k := range v {
				v[k] = F.Add(v[k], pad[k])
			}
			ent = append(ent, F.Pack(v)...)
		}
	}
	return
}

func extract(F Field, out []uint64, wd, idx int, v []uint64) {
	for h, pw := 0, uint64(1); h < wd; h, pw = h+1, F.Mul(pw, uint64(idx)) {
		for k := range v {
			if n := wd*k + h; n < len(out) {
				out[n] = F.Add(out[n], F.Mul(pw, v[k]))
			}
		}
	}
}

func (p *Party) dealIn(d *Deal, got map[int][]byte, own [2][]uint64) (sh [2][]uint64) {
	for m, F := range fields {
		sh[m] = make([]uint64, d.n[m])
		if !has(d.recv, p.me) {
			continue
		}
		for _, i := range d.dealers {
			var v []uint64
			switch {
			case i == p.me:
				v = own[m]
			case has(d.seeded(i), p.me):
				v = p.dealStream("point", i, p.me, d.name, F, d.delta(m))
			default:
				f := d.fld()
				v = unform(f.Form(i), got[i])[m]
				pad := p.dealStream("deal", i, p.me, d.name, F, len(v))
				for k := range v {
					v[k] = F.Sub(v[k], pad[k])
				}
			}
			extract(F, sh[m], d.wd, p.idx[i], v)
		}
	}
	return
}

func lohi(a, b int) (int, int) {
	if a < b {
		return a, b
	}
	return b, a
}
func (p *Party) runKeys(partners []int) {
	if p.replay {
		return
	}
	p.rk = map[int][]byte{}
	for _, j := range partners {
		lo, hi := lohi(p.me, j)
		p.rk[j] = readN(PRF(p.k[j], "run", p.rid, p.part(lo), p.part(hi)), 64)
	}
}
func (r *Run) rkHash(rk, rid []byte, i, j int) []byte {
	lo, hi := lohi(i, j)
	return readN(XOF("key", rk, rid, r.num(lo), r.num(hi)), 192)
}
func applyPad(F Field, v, pad []uint64, add bool) {
	for k := range v {
		if add {
			v[k] = F.Add(v[k], pad[k])
		} else {
			v[k] = F.Sub(v[k], pad[k])
		}
	}
}
func (p *Party) pad(F Field, v []uint64, l string, r int, set []int) {
	for _, j := range without(set, p.me) {
		lo, hi := lohi(p.me, j)
		applyPad(F, v, Draw(XOF(l, p.rk[j], p.num(lo), p.num(hi), u16(r)), F.M, len(v)), lo == p.me)
	}
}
func (p *Party) latePad(F Field, v []uint64, set []int) { p.padOn(p.rid, F, v, set) }
func (p *Party) padOn(cx []byte, F Field, v []uint64, set []int) {
	for _, j := range without(set, p.me) {
		lo, hi := lohi(p.me, j)
		applyPad(F, v, Draw(PRF(p.k[j], "pad", cx, p.part(lo), p.part(hi), u64(F.M)), F.M, len(v)), lo == p.me)
	}
}
func (p *Party) weight(F Field, set []int) uint64 {
	w := lagr(F, p.pts(set), 0)
	for i, s := range set {
		if s == p.me {
			return w[i]
		}
	}
	return 0
}

// ---------- relations ----------
const (
	mNone = iota
	mW
	mO
)

type Log struct {
	X, Y []uint64
	end  []int32
	d    []uint64 // linear part less mask; after the reply: zpub less that
}
type Eng struct {
	*Party
	Log
	dealers        []int
	W, Wq, O, Oq   []uint64
	nW, nO         int
	first          int
	val, mask, out []uint64
	lock           func()
}

func (e *Eng) rel(kind int, lin uint64, xy ...uint64) int {
	var m uint64
	switch kind {
	case mW:
		m = e.W[e.nW]
		e.nW++
	case mO:
		m = e.O[e.nO]
		e.nO++
	}
	x0 := subP(lin, m)
	v := x0
	for i := 0; i < len(xy); i += 2 {
		e.X = append(e.X, xy[i])
		e.Y = append(e.Y, xy[i+1])
		v = addP(v, mulP(xy[i], xy[i+1]))
	}
	e.end = append(e.end, int32(len(e.X)))
	e.d = append(e.d, x0)
	e.val = append(e.val, v)
	e.mask = append(e.mask, m)
	return len(e.val) - 1
}
func (e *Eng) show(v []uint64, rd int) []byte {
	if !has(e.dealers, e.me) {
		return nil
	}
	L := e.weight(FP, e.dealers)
	o := make([]uint64, len(v))
	for i := range v {
		o[i] = mulP(L, v[i])
	}
	e.pad(FP, o, "show pad", rd, e.dealers)
	return FP.Pack(o)
}
func (e *Eng) shown(z []uint64) {
	e.out = make([]uint64, len(z))
	for i := range z {
		e.out[i] = addP(e.mask[i], z[i])
		e.d[e.first+i] = subP(z[i], e.d[e.first+i])
	}
	e.first = len(e.d)
	e.val, e.mask = nil, nil
}

var inv2 = (P + 1) / 2

func signsOf(a, sq []uint64) []uint64 {
	r := make([]uint64, len(sq))
	for i := range sq {
		x, ok := sqrtP(sq[i])
		if !ok {
			fail("opened square %d is no nonzero square", i)
		}
		r[i] = x
	}
	r = batchInvP(r)
	for i := range r {
		r[i] = mulP(r[i], a[i])
	}
	return r
}
func bitOf(s uint64) uint64 { return mulP(addP(1, s), inv2) }
func number(b []uint64) uint64 {
	var s uint64
	for i := len(b) - 1; i >= 0; i-- {
		s = addP(addP(s, s), b[i])
	}
	return s
}

type seg struct{ lt, eq uint64 }
type cmp struct{ s []seg }

func digitFn(g [4]int64, b0, b1, pi uint64) uint64 {
	v := modP(g[0])
	v = addP(v, mulP(modP(g[1]-g[0]), b0))
	v = addP(v, mulP(modP(g[2]-g[0]), b1))
	return addP(v, mulP(modP(g[0]-g[1]-g[2]+g[3]), pi))
}
func newCmp(b, pi []uint64, bound uint64) *cmp {
	c := &cmp{}
	for i := len(pi) - 1; i >= 0; i-- {
		d := int(bound >> (2 * i) & 3)
		var lt, eq [4]int64
		for x := 0; x < 4; x++ {
			if x < d {
				lt[x] = 1
			}
		}
		eq[d] = 1
		c.s = append(c.s, seg{digitFn(lt, b[2*i], b[2*i+1], pi[i]), digitFn(eq, b[2*i], b[2*i+1], pi[i])})
	}
	return c
}

// lessStep makes the relations of one step; the result is applied after the reply
func (e *Eng) lessStep(cs []*cmp) func() {
	at := len(e.val)
	for _, c := range cs {
		n := len(c.s)
		for j := 0; j < n/2; j++ {
			e.rel(mW, 0, c.s[2*j].eq, c.s[2*j+1].lt)
			if 2*j+2 != n {
				e.rel(mW, 0, c.s[2*j].eq, c.s[2*j+1].eq)
			}
		}
	}
	return func() {
		for _, c := range cs {
			n := len(c.s)
			var ns []seg
			for j := 0; j < n/2; j++ {
				s := seg{lt: addP(c.s[2*j].lt, e.out[at])}
				at++
				if 2*j+2 != n {
					s.eq = e.out[at]
					at++
				}
				ns = append(ns, s)
			}
			if n%2 == 1 {
				ns = append(ns, c.s[n-1])
			}
			c.s = ns
		}
	}
}
func (e *Eng) pairs(b []uint64) {
	for i := 0; i < len(b)/2; i++ {
		e.rel(mW, 0, b[2*i+1], b[2*i])
	}
}

// ---------- noise, masks and cells ----------
var ths = [13]uint64{35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
	34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
	22182373592940, 14379542418763, 2514429550063}

type Coins struct {
	e  *Eng
	n  int
	b  []uint64 // 764 bits for each coin
	cs []*cmp
	m  [][128]uint64
}

func (c *Coins) cand(e int) []uint64 { o := 764*(e/2) + 676 + 44*(e%2); return c.b[o : o+44] }
func (c *Coins) join(A, B int) func(e int) func() {
	return func(e int) func() {
		at := len(c.e.val)
		var dst []int
		for X := 1; X <= A; X++ {
			for Y := 1; Y <= B; Y++ {
				if X&^A == 0 && Y&^B == 0 {
					c.e.rel(mW, 0, c.m[e][X], c.m[e][Y])
					dst = append(dst, X|Y)
				}
			}
		}
		return func() {
			for i, d := range dst {
				c.m[e][d] = c.e.out[at+i]
			}
		}
	}
}
func (c *Coins) step(s int) func() {
	if s == 0 {
		at := len(c.e.val)
		for a := 0; a < c.n; a++ {
			c.e.pairs(c.b[764*a : 764*a+552])
			c.e.pairs(c.b[764*a+676 : 764*a+764])
		}
		return func() {
			c.m = make([][128]uint64, 2*c.n)
			for a := 0; a < c.n; a++ {
				pi := c.e.out[at+320*a:]
				for i := 0; i < 13; i++ {
					u := min(i, 11)
					c.cs = append(c.cs, newCmp(c.b[764*a+46*u:], pi[23*u:23*u+23], ths[i]))
				}
				for t := 0; t < 2; t++ {
					e := 2*a + t
					r, q := c.cand(e), pi[276+22*t:276+22*t+22]
					c.cs = append(c.cs, newCmp(r, q, P))
					c.m[e][0] = 1
					for b := 0; b < 7; b++ {
						c.m[e][1<<b] = r[37+b]
					}
					c.m[e][6], c.m[e][24], c.m[e][96] = q[19], q[20], q[21]
				}
			}
		}
	}
	fin := []func(){c.e.lessStep(c.cs)}
	for e := 0; e < 2*c.n; e++ {
		if s == 1 {
			fin = append(fin, c.join(96, 24)(e), c.join(6, 1)(e))
		}
		if s == 2 {
			fin = append(fin, c.join(120, 7)(e))
		}
	}
	return func() {
		for _, f := range fin {
			f()
		}
	}
}
func (c *Coins) good(e int) uint64 { return c.cs[15*(e/2)+13+e%2].s[0].lt }
func (c *Coins) kept(e int) []uint64 {
	a := e / 2
	var E uint64
	for i := 0; i < 13; i++ {
		E = addP(E, mulP(1<<(31+min(i, 11)), c.cs[15*a+i].s[0].lt))
	}
	for j := 0; j < 4; j++ {
		E = addP(E, number(c.b[764*a+552+31*j:764*a+552+31*j+31]))
	}
	o := []uint64{addP(E, number(c.cand(e)))}
	for j := 0; j < 120; j++ {
		var s uint64
		for B := j; B < 128; B++ {
			if B&j == j {
				if bits.OnesCount(uint(B^j))&1 == 1 {
					s = subP(s, c.m[e][B])
				} else {
					s = addP(s, c.m[e][B])
				}
			}
		}
		o = append(o, s)
	}
	return o
}

// ---------- the check ----------
func sizeM(M int) (int, int) {
	b := 1
	for m := 1; m <= 1<<16; m *= 2 {
		if m+ceil(M, m) < b+ceil(M, b) {
			b = m
		}
	}
	return b, ceil(M, b)
}

// Part is a pair of vectors; y is in the base field but for the entries of yE
type Part struct {
	x      []E8
	y      []uint64
	yE     map[int]E8
	fx, fy []E8 // after the first fold, with the point 0 first
}

// weigh puts the products of a log into the part, from the power g on; it returns sum gamma^i d_i and the next power
func (pt *Part) weigh(l *Log, gamma, g E8) (E8, E8) {
	var z acc8
	k := 0
	for r := range l.d {
		z.addScal(&g, l.d[r])
		for ; k < int(l.end[r]); k++ {
			pt.x = append(pt.x, e8scal(&g, l.X[k]))
		}
		g = e8mul(&g, &gamma)
	}
	pt.y = append(pt.y, l.Y...)
	return z.get(), g
}

// H at zeta^2, ..., zeta^(2M1-2), then zeta, ..., zeta^(2M1-3)
func (pt *Part) fold1(M1, M2 int) []E8 {
	zeta := powP(7, (P-1)/uint64(2*M1))
	om := mulP(zeta, zeta)
	pf, pi := getPlan(M1, om), getPlan(M1, invP(om))
	tw := make([]uint64, M1)
	tw[0] = invP(uint64(M1))
	for i := 1; i < M1; i++ {
		tw[i] = mulP(tw[i-1], zeta)
	}
	odd := func(a []uint64) {
		pi.run(a)
		for i := range a {
			a[i] = mulP(a[i], tw[i])
		}
		pf.run(a)
	}
	ev, od := make([]acc8, M1), make([]acc8, M1)
	evE, odE := make([]E8, M1), make([]E8, M1)
	extCol := map[int]bool{}
	for k := range pt.yE {
		extCol[k%M2] = true
	}
	a := make([]uint64, M1)
	X, Y := make([]E8, M1), make([]E8, M1)
	tr := func(V []E8, comps int) {
		for c := 0; c < comps; c++ {
			for j := range a {
				a[j] = V[j][c]
			}
			odd(a)
			for j := range a {
				V[j][c] = a[j]
			}
		}
	}
	for k := 0; k < M2; k++ {
		for j := 0; j < M1; j++ {
			X[j], Y[j] = E8{}, E8{}
			if n := j*M2 + k; n < len(pt.x) {
				X[j], Y[j] = pt.x[n], pt.yAt(n)
			}
		}
		add := func(ac []acc8, e []E8) {
			for j := range X {
				if extCol[k] {
					t := e8mul(&X[j], &Y[j])
					e[j] = e8add(&e[j], &t)
				} else {
					ac[j].addScal(&X[j], Y[j][0])
				}
			}
		}
		add(ev, evE)
		tr(X, 8)
		if extCol[k] {
			tr(Y, 8)
		} else {
			tr(Y, 1)
		}
		add(od, odE)
	}
	var out []E8
	for j := 1; j < M1; j++ {
		t := ev[j].get()
		out = append(out, e8add(&t, &evE[j]))
	}
	for j := 0; j < M1-1; j++ {
		t := od[j].get()
		out = append(out, e8add(&t, &odE[j]))
	}
	return out
}
func (pt *Part) yAt(n int) E8 {
	if v, ok := pt.yE[n]; ok {
		return v
	}
	return E8{pt.y[n]}
}

// Lagrange weights at g for base points pts, given the inverse denominators
func e8lagr(g E8, pts, den []uint64) []E8 {
	d := make([]E8, len(pts))
	V := E8{1}
	for i, x := range pts {
		d[i] = g
		d[i][0] = subP(g[0], x)
		V = e8mul(&V, &d[i])
	}
	d = e8batchInv(d)
	for i := range d {
		t := e8mul(&d[i], &V)
		d[i] = e8scal(&t, den[i])
	}
	return d
}
func denoms(pts []uint64) []uint64 {
	d := make([]uint64, len(pts))
	for i, a := range pts {
		d[i] = 1
		for j, b := range pts {
			if i != j {
				d[i] = mulP(d[i], subP(a, b))
			}
		}
	}
	return batchInvP(d)
}
func foldPts(M1 int) []uint64 { // zeta^0, zeta^2, ..., then zeta, zeta^3, ...
	zeta := powP(7, (P-1)/uint64(2*M1))
	var p []uint64
	for j := 0; j < M1; j++ {
		p = append(p, powP(zeta, uint64(2*j)))
	}
	for j := 0; j < M1-1; j++ {
		p = append(p, powP(zeta, uint64(2*j+1)))
	}
	return p
}
func ints(n int) []uint64 {
	p := make([]uint64, n+1)
	for i := range p {
		p[i] = uint64(i)
	}
	return p
}
func e8dot(w, v []E8) E8 {
	var s E8
	for i := range w {
		t := e8mul(&w[i], &v[i])
		s = e8add(&s, &t)
	}
	return s
}
func (pt *Part) eval1(M1, M2 int, g, x0, y0 E8) {
	pts := foldPts(M1)[:M1]
	w := e8lagr(g, pts, denoms(pts))
	pt.fx, pt.fy = make([]E8, M2+1), make([]E8, M2+1)
	pt.fx[0], pt.fy[0] = x0, y0
	for n := range pt.x {
		j, k := n/M2, n%M2+1
		t := e8mul(&w[j], &pt.x[n])
		pt.fx[k] = e8add(&pt.fx[k], &t)
		if v, ok := pt.yE[n]; ok {
			t = e8mul(&w[j], &v)
		} else {
			t = e8scal(&w[j], pt.y[n])
		}
		pt.fy[k] = e8add(&pt.fy[k], &t)
	}
	pt.x, pt.y, pt.yE = nil, nil, nil
}

// z after the first fold from the shares of H
func z1(M1 int, z E8, H []E8, g E8) E8 {
	for j := 0; j < M1-1; j++ {
		z = e8sub(&z, &H[j])
	}
	pts := foldPts(M1)
	return e8dot(e8lagr(g, pts, denoms(pts)), append([]E8{z}, H...))
}

// H at 0, 2, 3, ..., 2M2
func (pt *Part) fold2(M2 int) []E8 {
	out := []E8{e8mul(&pt.fx[0], &pt.fy[0])}
	for j := 2; j <= M2; j++ {
		out = append(out, e8mul(&pt.fx[j], &pt.fy[j]))
	}
	den := denoms(ints(M2))
	inv := batchInvP(ints(2 * M2)[1:])
	for e := M2 + 1; e <= 2*M2; e++ {
		V := uint64(1)
		for j := 0; j <= M2; j++ {
			V = mulP(V, uint64(e-j))
		}
		var ax, ay acc8
		for j := 0; j <= M2; j++ {
			w := mulP(mulP(V, den[j]), inv[e-j-1])
			ax.addScal(&pt.fx[j], w)
			ay.addScal(&pt.fy[j], w)
		}
		x, y := ax.get(), ay.get()
		out = append(out, e8mul(&x, &y))
	}
	return out
}
func (pt *Part) eval2(M2 int, g E8) (E8, E8) {
	w := e8lagr(g, ints(M2), denoms(ints(M2)))
	return e8dot(w, pt.fx), e8dot(w, pt.fy)
}
func z2(M2 int, z E8, H []E8, g E8) E8 {
	for j := 1; j < M2; j++ {
		z = e8sub(&z, &H[j])
	}
	all := append([]E8{H[0], z}, H[1:]...)
	return e8dot(e8lagr(g, ints(2*M2), denoms(ints(2*M2))), all)
}
func testG2(g E8, M2 int) {
	if g[1]|g[2]|g[3]|g[4]|g[5]|g[6]|g[7] == 0 && g[0] >= 1 && g[0] <= uint64(M2) {
		fail("third coin is a point")
	}
}

func checkFlds(step, M1, M2 int, dealers, S, holders []int) []Fld {
	switch step {
	case 1:
		return []Fld{{Route: List, Senders: dealers, Form: same(vp(8), vq(16))}}
	case 2:
		return []Fld{{Route: Sum, Senders: dealers, Form: same(vp(8 * (2*M1 - 2)))}}
	case 4:
		return []Fld{{Route: Sum, Senders: dealers, Form: same(vp(16 * M2))}}
	case 3, 5:
		return []Fld{{Route: List, Senders: dealers, Form: same(vp(8))}}
	case 6:
		return []Fld{{Route: Echo, Name: []byte("gate"), Senders: S, Recv: others(holders), Form: func(s int) []Vec {
			if has(dealers, s) {
				return []Vec{vp(8), vq(16), vp(24), vp(8)}
			}
			return []Vec{vp(8), vq(16)}
		}}}
	}
	return []Fld{emptyEcho("locked", S, holders)}
}
func emptyEcho(name string, from, to []int) Fld {
	return Fld{Route: Echo, Name: []byte(name), Senders: from, Recv: others(to), Form: same()}
}
func (r *Run) mustFit(F Field, ent map[int][]byte, f *Fld, set []int, a, deg int, what string) []uint64 {
	rows := rowsOf(ent, f, set, a)
	v, ok := fit0(F, r.pts(set), rows, deg)
	if !ok {
		panic(failure{"Fit: " + what, &ShareList{F, r.pts(set), rows}})
	}
	return v
}

// public tests of the check on the entries of a step
func (r *Run) checkTests(step int, f *Fld, ent map[int][]byte, dealers, S []int, M2 int) (E8, []uint64) {
	switch step {
	case 1:
		return e8at(r.mustFit(FP, ent, f, dealers, 0, r.f, "coin"), 0), r.mustFit(FQ, ent, f, dealers, 1, r.f, "coin q")
	case 3, 5:
		g := e8at(r.mustFit(FP, ent, f, dealers, 0, r.f, "coin"), 0)
		if step == 5 {
			testG2(g, M2)
		}
		return g, nil
	case 6:
		r.mustFit(FP, ent, f, S, 0, r.f, "Comb")
		r.mustFit(FQ, ent, f, S, 1, r.f, "Comb q")
		r.mustFit(FP, ent, f, dealers, 3, r.f, "Comb working")
		v := r.mustFit(FP, ent, f, dealers, 2, r.f, "xyz")
		x, y := e8at(v, 0), e8at(v, 1)
		if e8mul(&x, &y) != e8at(v, 2) {
			fail("x y differs from z")
		}
	}
	return E8{}, nil
}

// check runs rounds r0 .. r0+5 and then the commit point; base is the place of element 0 in W
func (e *Eng) check(r0, M, base int, S []int) {
	M1, M2 := sizeM(M)
	if len(e.X) != M {
		panic("M")
	}
	dealer := has(e.dealers, e.me)
	el := func(i int) E8 { return e8at(e.W[base:], i) }
	round := func(step int, ent []byte) (*Rep, E8, []uint64) {
		fl := checkFlds(step, M1, M2, e.dealers, S, S)
		R := e.Round(r0+step-1, fl, [][]byte{ent}, S, false)
		g, gq := e.checkTests(step, &fl[0], R.ent[0], e.dealers, S, M2)
		return R, g, gq
	}
	mul := func(step int, H []E8, m0, n int) []E8 {
		for i := range H {
			m := el(m0 + i)
			H[i] = e8sub(&H[i], &m)
		}
		R, _, _ := round(step, e.show(e8flat(H...), r0+step-1))
		H = make([]E8, n)
		for i := range H {
			m, s := el(m0+i), e8at(R.sum[0][0], i)
			H[i] = e8add(&m, &s)
		}
		return H
	}
	_, gc, gq := round(1, cat(FP.Pack(e8flat(el(0))), FQ.Pack(e.Wq)))
	var pt Part
	var z, x, y E8
	var H []E8
	if dealer {
		z, _ = pt.weigh(&e.Log, gc, gc)
		H = pt.fold1(M1, M2)
	}
	e.Log = Log{}
	H = mul(2, H, 3, 2*M1-2)
	_, g1, _ := round(3, FP.Pack(e8flat(el(1))))
	if dealer {
		z = z1(M1, z, H, g1)
		pt.eval1(M1, M2, g1, el(2*M1+1), el(2*M1+2))
		H = pt.fold2(M2)
	} else {
		H = nil
	}
	H = mul(4, H, 2*M1+3, 2*M2)
	_, g2, _ := round(5, FP.Pack(e8flat(el(2))))
	comb := func(x Ext, g, v []uint64) []byte {
		return x.F.Pack(x.Comb(g, v[len(v)-x.D:], v[:len(v)-x.D]))
	}
	ent := cat(comb(EP8, gc[:], e.O), comb(EQ16, gq, e.Oq))
	if dealer {
		z = z2(M2, z, H, g2)
		x, y = pt.eval2(M2, g2)
		ent = cat(ent, FP.Pack(e8flat(x, y, z)), comb(EP8, gc[:], e.W))
	}
	round(6, ent)
	if e.lock != nil {
		e.lock()
	}
	round(7, nil)
}

func (c *Coord) check(r0, M int, dealers, S []int) {
	M1, M2 := sizeM(M)
	for step := 1; step <= 7; step++ {
		fl := checkFlds(step, M1, M2, dealers, S, S)
		m := c.Recv(r0+step-1, fl, S, never)
		c.checkTests(step, &fl[0], m.ent[0], dealers, S, M2)
		c.Send(r0+step-1, fl, m, S, S, nil, nil)
	}
}
