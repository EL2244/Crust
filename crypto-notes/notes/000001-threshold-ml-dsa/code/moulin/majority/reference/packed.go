package main

import "slices"

type PDeal struct {
	F              Field
	name           string
	side           []int
	dg, op, cnt, n int
	pos            []int // by place: the position in the side, or -1
}
type Packed struct {
	*Batch
	m, c, G, wd, b, R int
	nmx, nun, nzr     int
	zr, st            [13]int
	M, M1, M2, fb     int
	d                 [3]*PDeal
	sl                []int
	posH              []int
}

func newPacked(b *Batch) *Packed {
	k := &Packed{Batch: b, m: len(b.S), c: ceil(256, b.kappa), G: ceil(b.K, b.kappa), wd: len(b.S) - b.f, fb: b.f + b.kappa - 1}
	k.b = 11 * k.c * b.K
	k.R = 22*k.b + 764*k.G
	k.nmx = k.c * ceil(11*b.K, k.wd)
	k.nun = ceil(11*k.c*b.Kc+242*k.G, k.wd)
	k.zr[3], k.zr[4] = k.R, 3*k.b+764*k.G
	for i, v := range []int{320, 352, 373, 75, 30, 15, 2} {
		k.zr[5+i] = v * k.G
	}
	for n := 4; n <= 12; n++ {
		k.st[n] = k.st[n-1] + k.zr[n-1]
	}
	k.nzr = ceil(k.st[12], k.wd)
	k.M = max(82*k.b+3457*k.G+k.c+1, 2816*b.K)
	k.M1, k.M2 = sizeM(k.M)
	mk := func(F Field, name string, side []int, dg, cnt int) *PDeal {
		return &PDeal{F, name, side, dg, len(side) - dg - 1, cnt, ceil(cnt, k.wd), positions(side, k.m)}
	}
	k.d[0] = mk(FP, "plain", b.S, k.fb, k.wd*k.nmx+k.R+3*k.b+1929*k.G+24)
	k.d[1] = mk(FP, "kept", b.H, b.f, k.wd*b.kappa*k.nun+2816+256*b.K+8*(4+2*k.M1-2+2+2*k.M2+1)+b.mac[0])
	k.d[2] = mk(FQ, "kept", b.H, b.f, 2816*b.Kc+b.mac[1]+32)
	k.posH = k.d[1].pos
	k.sl = []int{0}
	for h := 1; h < b.kappa; h++ {
		k.sl = append(k.sl, 128+h)
	}
	return k
}
func rank(j, i, m int) int { return ((j-i)%m + m) % m }
func positions(side []int, m int) []int {
	o := make([]int, m)
	for p := range o {
		o[p] = slices.Index(side, p)
	}
	return o
}
func (d *PDeal) corrects(i, j, n int) bool {
	m := len(d.side)
	i, j = d.pos[i], d.pos[j]
	if j == i || rank(j, n, m) >= d.op {
		return false
	}
	return !(i >= 0 && rank(i, n, m) >= d.op && rank(j, n, m) == 0)
}
func (d *PDeal) given(j, wd int) int {
	t := 0
	for n := 0; n < d.n && d.pos[j] >= 0; n++ {
		if rank(d.pos[j], n, len(d.side)) < d.op {
			t += min(wd, d.cnt-wd*n)
		}
	}
	return t
}
func (k *Packed) nz() int { return k.nmx + k.nun + k.nzr }
func (k *Packed) crd(v, g int) (int, int) {
	return k.c*(11*v+g/256) + g%256%k.c, g % 256 / k.c
}
func (k *Packed) mx(p int) int {
	u := p / k.c
	return k.wd*(k.c*(u/k.wd)+p%k.c) + u%k.wd
}
func (k *Packed) un(n, h int) int { return k.wd*(k.kappa*(n/k.wd)+h) + n%k.wd }
func (k *Packed) blk(n, e, p int) int {
	return 44*k.c*(n*(p/(44*k.c))+e) + p%(44*k.c)
}
func (k *Packed) sent(rd int) int {
	switch rd {
	case 5, 6:
		return k.b + k.zr[rd]
	case 11:
		return 244 * k.G
	}
	return k.zr[rd]
}
func (k *Packed) back(rd int) (toS, toW int) {
	switch rd {
	case 3:
		return 2 * k.R, 0
	case 6:
		return k.zr[6], k.kappa * k.b
	case 11:
		return 0, 0
	}
	return k.sent(rd), 0
}
func (k *Packed) unp(live []int, j int) int { return 11*k.c*live[j/(11*k.c)] + j%(11*k.c) }
func (k *Packed) maskNo(rd, j int, live []int) int {
	switch {
	case rd == 5 && j < k.b:
		return k.mx(j)
	case rd == 6 && j < k.b:
		return k.wd*k.nmx + k.unp(live, j)
	case rd == 11 && j >= 2*k.G:
		return k.wd*k.nmx + 11*k.c*k.Kc + j - 2*k.G
	case rd == 5 || rd == 6:
		j -= k.b
	}
	return k.wd*(k.nmx+k.nun) + k.st[rd] + j
}
func (k *Packed) due(j, n, m int) int {
	t := 0
	for i := 0; i < n && j >= 0; i++ {
		if rank(j, i, m) >= k.f {
			t++
		}
	}
	return t
}
func (k *Packed) flds(rd int) []Fld {
	S, D, H := k.S, k.D, k.H
	if rd == 2 {
		return append([]Fld{{Route: Give, Senders: S, Form: func(i int) []Vec {
			var v []Vec
			for _, d := range k.d {
				if d.pos[i] >= 0 {
					v = append(v, Vec{d.F, d.n * (d.op - 1)})
				} else {
					v = append(v, Vec{d.F, d.n * d.op})
				}
			}
			return append(v, vp((k.kappa-1)*k.nz()))
		}, Priv: func(j int) []Vec {
			return []Vec{vp(k.d[0].given(j, k.wd)), vp(k.d[1].given(j, k.wd)), vq(k.d[2].given(j, k.wd))}
		}}}, k.tail2()...)
	}
	if rd <= 11 {
		a, b := k.back(rd)
		g := Fld{Route: Give, Senders: S, Form: same(vp(k.sent(rd))), Priv: func(j int) []Vec {
			return []Vec{vp(k.due(j, a, k.m)), vp(k.due(k.posH[j], b, len(H)))}
		}}
		switch rd {
		case 3:
			return append([]Fld{g}, k.tail3()...)
		case 4:
			return append([]Fld{g}, k.tail4()...)
		case 7:
			return []Fld{{Route: Sum, Senders: D, Form: same(vp(256 * k.K))}, g, word(vq(1536 * k.K))}
		case 11:
			return []Fld{g, word(vp(244 * k.G * k.kappa)), emptyEcho("held", S, H)}
		}
		return []Fld{g}
	}
	switch rd {
	case 12:
		return []Fld{{Route: List, Senders: D, Form: same(vp(8), vp(8), vq(16))}}
	case 13:
		return []Fld{{Route: Sum, Senders: S, Form: same(vp(8 * (2*k.M1 - 2)))}}
	case 15:
		return []Fld{{Route: Sum, Senders: S, Form: same(vp(16 * k.M2))}}
	case 14, 16:
		return []Fld{{Route: List, Senders: D, Form: same(vp(8))}}
	case 17:
		return []Fld{{Route: Echo, Name: []byte("gate"), Senders: S, Recv: others(H), Form: func(s int) []Vec {
			if has(H, s) {
				return []Vec{vp(16), vp(8), vp(24), vp(8), vq(16)}
			}
			return []Vec{vp(16), vp(8)}
		}}}
	}
	return []Fld{emptyEcho("locked", S, H)}
}

// deal returns the corrections, the own points and the values at the points at of the first nAt dealings
func (k *Packed) deal(p *Party, d *PDeal, at []int, nAt int) (corr, own []uint64, vals [][]uint64) {
	F, m := d.F, len(d.side)
	v := map[int][]uint64{}
	for _, j := range without(d.side, p.me) {
		v[j] = p.dealStream("point", p.me, j, d.name, F, d.n)
	}
	fix, rows := make([][]int, m), make([][][]uint64, m)
	for r := range fix {
		for _, j := range without(d.side, p.me) {
			if !d.corrects(p.me, j, r) {
				fix[r] = append(fix[r], j)
				rows[r] = append(rows[r], v[j])
			}
		}
		if len(fix[r]) != d.dg+1 {
			panic("fixers")
		}
	}
	eval := func(x, n int) []uint64 {
		w, o := make([][]uint64, m), make([]uint64, n)
		for r := range w {
			w[r] = lagr(F, p.pts(fix[r]), x)
		}
		for i := range o {
			o[i] = dot(F, w[i%m], rows[i%m], i)
		}
		return o
	}
	for _, j := range without(d.side, p.me) {
		pj := eval(p.idx[j], d.n)
		for n := range pj {
			if d.corrects(p.me, j, n) {
				corr = append(corr, F.Sub(pj[n], v[j][n]))
			}
		}
	}
	if d.pos[p.me] >= 0 {
		own = eval(p.idx[p.me], d.n)
	}
	for _, x := range at {
		vals = append(vals, eval(x, nAt))
	}
	return
}
func (k *Packed) dealt(p *Party, d *PDeal, own, got []uint64) []uint64 {
	o := make([]uint64, d.cnt)
	if d.pos[p.me] < 0 {
		return o
	}
	for _, i := range k.S {
		v := own
		if i != p.me {
			v = p.dealStream("point", i, p.me, d.name, d.F, d.n)
		}
		extract(d.F, o, k.wd, p.idx[i], v)
	}
	for n := range o {
		if rank(d.pos[p.me], n/k.wd, len(d.side)) < d.op {
			o[n], got = d.F.Add(o[n], got[0]), got[1:]
		}
	}
	return o
}
func hinv(a []uint64) {
	hadamard(a)
	i := invP(256)
	for n := range a[:256] {
		a[n] = mulP(a[n], i)
	}
}

// masks returns the dealer's vector and the party's values of all full-degree masks
func (k *Packed) masks(p *Party, sl0 [][]uint64, zero1 []uint64) (vec, Z []uint64) {
	nz := k.nz()
	tg := make([][]uint64, k.kappa)
	for h := range tg {
		tg[h] = make([]uint64, nz)
		for n := 0; n < k.nun; n++ {
			tg[h][k.nmx+n] = zero1[k.kappa*n+h]
		}
	}
	a := make([]uint64, k.c*k.kappa)
	for u := 0; u < k.nmx/k.c; u++ {
		for h := range tg {
			copy(a[k.c*h:], sl0[h][k.c*u:k.c*u+k.c])
		}
		hinv(a)
		for h := range tg {
			copy(tg[h][k.c*u:], a[k.c*h:k.c*h+k.c])
		}
	}
	pts, rows := []int{0}, [][]uint64{tg[0]}
	for _, j := range without(k.S, p.me) {
		pts, rows = append(pts, p.idx[j]), append(rows, p.dealStream("deal", p.me, j, "plain", FP, nz))
	}
	v, _ := fitAt(FP, pts, rows, k.m-1, append([]int{p.idx[p.me]}, k.sl[1:]...))
	for n := 0; n < nz; n++ {
		for h := 1; h < k.kappa; h++ {
			vec = append(vec, subP(v[h][n], tg[h][n]))
		}
	}
	Z = make([]uint64, k.wd*nz)
	for _, i := range k.S {
		z := v[0]
		if i != p.me {
			z = p.dealStream("deal", i, p.me, "plain", FP, nz)
		}
		extract(FP, Z, k.wd, p.idx[i], z)
	}
	return
}
func (k *Packed) spreadBack(j, n, m int, got []uint64) []uint64 {
	o := make([]uint64, n)
	for i := 0; i < n && j >= 0; i++ {
		if rank(j, i, m) >= k.f {
			o[i], got = got[0], got[1:]
		}
	}
	return o
}
func (k *Packed) tests(rd int, f *Fld, ent map[int][]byte, vs E8) (g, s E8, gq []uint64) {
	switch rd {
	case 12:
		g, s = e8at(k.mustFit(FP, ent, f, k.D, 0, k.f, "coin"), 0), e8at(k.mustFit(FP, ent, f, k.D, 1, k.f, "coin"), 0)
		if s == (E8{}) {
			fail("slot coin is 0")
		}
		gq = k.mustFit(FQ, ent, f, k.D, 2, k.f, "coin q")
	case 14, 16:
		g = e8at(k.mustFit(FP, ent, f, k.D, 0, k.f, "coin"), 0)
		if rd == 16 {
			testG2(g, k.M2)
		}
	case 17:
		xy, ok := fitAt(FP, k.pts(k.S), rowsOf(ent, f, k.S, 0), k.fb, k.sl)
		if !ok {
			fail("Fit: x, y")
		}
		k.mustFit(FP, ent, f, k.S, 1, k.fb, "Comb on S")
		v := k.mustFit(FP, ent, f, k.H, 2, k.f, "xyz")
		k.mustFit(FP, ent, f, k.H, 3, k.f, "Comb on W")
		k.mustFit(FQ, ent, f, k.H, 4, k.f, "Comb q")
		x, y, pw := e8at(v, 0), e8at(v, 1), vs
		t := e8mul(&x, &y)
		for h := range xy {
			x, y = e8at(xy[h], 0), e8at(xy[h], 1)
			x = e8mul(&x, &y)
			x = e8mul(&x, &pw)
			t, pw = e8add(&t, &x), e8mul(&pw, &vs)
		}
		if t != e8at(v, 2) {
			fail("x y differs from z")
		}
	}
	return
}
func (k *Packed) chosen(a int, o []uint64) int {
	for _, b := range o[:2*k.G*k.kappa] {
		if b > 1 {
			fail("no bit")
		}
	}
	i, h := a/k.kappa, a%k.kappa
	if g := firstGood(o[k.kappa*2*i+h], o[k.kappa*(2*i+1)+h]); g >= 0 {
		return 2*i + g
	}
	return -1
}
func horner(g E8, n int, at func(int) uint64) E8 { // sum g^(i+1) at(i)
	var a E8
	for i := n - 1; i >= 0; i-- {
		a[0] = addP(a[0], at(i))
		a = e8mul(&a, &g)
	}
	return a
}

func (x *BP) packed(w *World) {
	p, k, K, S := x.p, x.pk, x.K, x.S
	holder := has(x.H, p.me)
	x.open()
	c0, o0, sl0 := k.deal(p, k.d[0], k.sl, k.nmx)
	c1, o1, z1s := k.deal(p, k.d[1], []int{0}, k.kappa*k.nun)
	c2, o2, _ := k.deal(p, k.d[2], nil, 0)
	vec, Z := k.masks(p, sl0, z1s[0])
	fl := x.flds(2)
	R := p.Round(2, fl, append([][]byte{cat(FP.Pack(c0), FP.Pack(c1), FQ.Pack(c2), FP.Pack(vec))}, x.ent2()...), S, false)
	salt1 := R.word[len(R.word)-1]
	g := unform(fl[0].Priv(p.me), R.word[0])
	d0, d1, d2 := k.dealt(p, k.d[0], o0, g[0]), k.dealt(p, k.d[1], o1, g[1]), k.dealt(p, k.d[2], o2, g[2])
	src := d0[k.wd*k.nmx:][:k.R]
	e := &Eng{Party: p, W: d0, nW: k.wd*k.nmx + k.R}
	s0 := k.wd * k.kappa * k.nun
	e2 := &Eng{Party: p, dealers: x.D, O: d1, nO: s0 + 2816}
	el := func(i int) E8 { return e8at(d1[s0+2816+256*K:], i) }
	xh := make([]uint64, 2816*x.Kc)
	for n := range xh {
		xh[n] = d1[k.un(k.crd(n/2816, n%2816))]
	}
	var live []int
	backS := [][]uint64{d0[:len(d0)-8]}
	var backW []uint64
	// open sends the values; it returns the reply and the shares returned to S
	open := func(rd int, v []uint64, ent ...[]byte) (*Rep, []uint64) {
		o := make([]uint64, len(v))
		for j := range v {
			o[j] = subP(v[j], Z[k.maskNo(rd, j, live)])
		}
		fl, gi := x.flds(rd), 0
		if rd == 7 {
			gi = 1
		}
		ent = append(append(append([][]byte{}, ent[:gi]...), FP.Pack(o)), ent[gi:]...)
		R := p.Round(rd, fl, ent, S, false)
		g := unform(fl[gi].Priv(p.me), R.word[gi])
		a, b := k.back(rd)
		if b > 0 {
			backW = k.spreadBack(k.posH[p.me], b, len(x.H), g[1])
		}
		backS = append(backS, k.spreadBack(p.me, a, k.m, g[0]))
		return R, backS[len(backS)-1]
	}
	sq := make([]uint64, k.R)
	for n, a := range src {
		sq[n] = mulP(a, a)
	}
	R, r := open(3, sq, nil, x.rounding(xh, d2, salt1), nil)
	rt, ri := r[:k.R], r[k.R:]
	for n, a := range src {
		e.rel(mNone, 0, subP(a, rt[n]), addP(a, rt[n]))
		e.rel(mNone, P-1, ri[n], rt[n])
	}
	e.shown(make([]uint64, 2*k.R))
	live, seeds, sums := x.auditEnt(xh, d2, R.word[3])
	sg := func(xy []uint64, om uint64, n int) []uint64 { return append(xy, mulP(om, src[n]), ri[n]) }
	for j := 0; j < 3*k.b; j++ {
		t, q := j/(44*k.c)%3, 44*k.c*(j/(132*k.c))+j%(44*k.c)
		var xy []uint64
		var lin uint64
		switch t {
		case 0:
			for i := 0; i < 14; i++ {
				xy = sg(xy, half(wt2[i]), k.blk(22, i, q))
			}
		case 1:
			for i := 14; i <= 20; i++ {
				xy = sg(xy, inv2, k.blk(22, i, q))
			}
			lin = half(7)
		default:
			xy = sg(xy, 1, k.blk(22, 21, q))
		}
		e.rel(mW, lin, xy...)
	}
	for n := 0; n < 764*k.G; n++ {
		e.rel(mW, inv2, sg(nil, inv2, 22*k.b+n)...)
	}
	_, r = open(4, e.val, seeds, sums)
	e.shown(r)
	n4 := len(e.d)
	sm := e.out[:3*k.b]
	co := &Coins{e: e, n: k.G, b: e.out[3*k.b:]}
	for q := 0; q < k.b; q++ {
		var xy []uint64
		for i := 0; i < 14; i++ {
			xy = sg(xy, half(wt[i]), k.blk(22, i, q))
		}
		e.rel(mNone, 0, append(xy, sm[k.blk(3, 0, q)], sm[k.blk(3, 1, q)])...)
	}
	fin := co.step(0)
	_, r = open(5, e.val)
	mixed := make([]uint64, k.b)
	for q := range mixed {
		mixed[q] = addP(d0[k.mx(q)], r[q])
	}
	e.shown(append(make([]uint64, k.b), r[k.b:]...))
	fin()
	for q := 0; q < k.b; q++ {
		u := q / k.c
		e.rel(mNone, 0, sm[k.blk(3, 2, q)], paley(u%44, func(t int) uint64 { return mixed[k.c*(u-u%44+t)+q%k.c] }))
	}
	fin = co.step(1)
	_, r = open(6, e.val)
	e.shown(append(make([]uint64, k.b), r...))
	fin()
	nc := func(q, h int) uint64 { return addP(d1[k.un(k.unp(live, q), h)], backW[k.kappa*q+h]) }
	var xs [][]uint64
	for a := 0; a < K; a++ {
		v := make([]uint64, 2816)
		for g := range v {
			v[g] = nc(k.crd(a, g))
		}
		xs = append(xs, v)
	}
	e2.uRelations(xs, d1[s0:s0+2816])
	fin = co.step(2)
	R, r = open(7, e.val, e2.show(e2.val, 7), nil)
	e.shown(r)
	fin()
	e2.shown(R.sum[0][0])
	wp, _ := FQ.Unpack(R.word[2], 1536*K)
	for rd := 8; rd <= 10; rd++ {
		fin = co.step(rd - 5)
		_, r = open(rd, e.val)
		e.shown(r)
		fin()
	}
	for c := 0; c < 2*k.G; c++ {
		e.rel(mNone, co.good(c))
	}
	for c := 0; c < 2*k.G; c++ {
		for _, v := range co.kept(c) {
			e.rel(mNone, v)
		}
	}
	R, _ = open(11, e.val, nil, nil)
	e.shown(make([]uint64, 244*k.G))
	n1 := len(e.d)
	o, _ := FP.Unpack(R.word[1], 244*k.G*k.kappa)
	td := func(j, h int) uint64 {
		if j < 2*k.G {
			return o[k.kappa*j+h]
		}
		return addP(o[k.kappa*j+h], d1[k.un(11*k.c*x.Kc+j-2*k.G, h)])
	}
	for a := 0; a < K; a++ {
		t := &Attempt{x: xs[a], u: e2.out[256*a : 256*a+256], yhat: d2[2816*live[a]:][:2816], wpub: wp[1536*a:][:1536]}
		c := k.chosen(a, o)
		t.void = c < 0
		for i := 0; i < 121 && c >= 0; i++ {
			t.kept = append(t.kept, td(2*k.G+121*c+i, a%k.kappa))
		}
		x.att = append(x.att, t)
	}
	// the check
	var vs E8
	round := func(rd int, ent []byte) (*Rep, E8, E8, []uint64) {
		fl := x.flds(rd)
		R := p.Round(rd, fl, [][]byte{ent}, S, false)
		a, b, c := k.tests(rd, &fl[0], R.ent[0], vs)
		return R, a, b, c
	}
	_, gc, vs, gq := round(12, cat(FP.Pack(e8flat(el(0))), FP.Pack(e8flat(el(1))), FQ.Pack(d2[len(d2)-16:])))
	vp := []E8{vs}
	for h := 1; h < k.kappa; h++ {
		vp = append(vp, e8mul(&vp[h-1], &vs))
	}
	var p1, p2 Part
	lin, gn := p1.weigh(&e.Log, gc, gc)
	e.Log = Log{}
	p1.x, p1.y = append(p1.x, e8sub(&E8{}, &lin)), append(p1.y, 1)
	ups := make([]E8, k.c*k.kappa)
	for r, pw := 0, (E8{1}); r < k.c; r, pw = r+1, e8mul(&pw, &gc) {
		for h := range vp {
			ups[k.c*h+r] = e8mul(&pw, &vp[h])
		}
	}
	for c := 0; c < 8; c++ {
		a := make([]uint64, 256)
		for i := range a {
			a[i] = ups[i][c]
		}
		hinv(a)
		for i := range a {
			ups[i][c] = a[i]
		}
	}
	vi, lw := e8batchInv(vp), lagr(FP, k.sl, p.idx[p.me])
	gC, lead := e8pow(gc, uint64(k.c)), e8pow(gc, uint64(n4+1))
	p1.yE = map[int]E8{}
	for r := 0; r < k.c; r++ {
		var a, y E8
		for u := 11*K - 1; u >= 0; u-- {
			a = e8mul(&a, &gC)
			a[0] = addP(a[0], mixed[k.c*u+r])
		}
		a = e8mul(&a, &lead)
		for h := range vp {
			t := e8mul(&ups[k.c*h+r], &vi[h])
			t = e8scal(&t, lw[h])
			y = e8add(&y, &t)
		}
		p1.yE[len(p1.x)] = y
		p1.x, p1.y = append(p1.x, e8sub(&E8{}, &a)), append(p1.y, 0)
	}
	if len(p1.x) != 82*k.b+3457*k.G+k.c+1 {
		panic("M")
	}
	var z, Ls E8
	if holder {
		z, _ = p2.weigh(&e2.Log, gc, gn)
		g1, g2 := e8pow(gc, uint64(n4+k.b+320*k.G)), e8pow(gc, uint64(n1-244*k.G))
		for h := range vp {
			a, b := horner(gc, k.b, func(q int) uint64 { return nc(q, h) }), horner(gc, 244*k.G, func(j int) uint64 { return td(j, h) })
			a, b = e8mul(&a, &g1), e8mul(&b, &g2)
			a = e8add(&a, &b)
			a = e8mul(&a, &vp[h])
			z = e8add(&z, &a)
		}
	}
	for h := range vp {
		t := e8scal(&vp[h], lagr(FP, p.pts(S), k.sl[h])[p.me])
		Ls = e8add(&Ls, &t)
	}
	LD := p.weight(FP, x.D)
	fold := func(rd, m0 int, f func(*Part) []E8) []E8 {
		H := f(&p1)
		for i := range H {
			H[i] = e8mul(&H[i], &Ls)
		}
		if has(x.D, p.me) {
			for i, t := range f(&p2) {
				m := el(m0 + i)
				t = e8sub(&t, &m)
				t = e8scal(&t, LD)
				H[i] = e8add(&H[i], &t)
			}
		}
		v := e8flat(H...)
		p.pad(FP, v, "show pad", rd, S)
		R, _, _, _ := round(rd, FP.Pack(v))
		for i := range H {
			m, s := el(m0+i), e8at(R.sum[0][0], i)
			H[i] = e8add(&m, &s)
		}
		return H
	}
	M1, M2 := k.M1, k.M2
	H := fold(13, 4, func(t *Part) []E8 { return t.fold1(M1, M2) })
	_, g1, _, _ := round(14, FP.Pack(e8flat(el(2))))
	z = z1(M1, z, H, g1)
	tail := d0[len(d0)-24:]
	p1.eval1(M1, M2, g1, e8at(tail, 0), e8at(tail, 1))
	p2.eval1(M1, M2, g1, el(2*M1+2), el(2*M1+3))
	H = fold(15, 2*M1+4, func(t *Part) []E8 { return t.fold2(M2) })
	_, g2, _, _ := round(16, FP.Pack(e8flat(el(3))))
	x1, y1 := p1.eval2(M2, g2)
	ent := cat(FP.Pack(e8flat(x1, y1)), FP.Pack(EP8.Comb(gc[:], tail[16:], backS...)))
	if holder {
		x2, y2 := p2.eval2(M2, g2)
		ent = cat(ent, FP.Pack(e8flat(x2, y2, z2(M2, z, H, g2))), FP.Pack(EP8.Comb(gc[:], d1[len(d1)-8:], d1[:len(d1)-8], backW)),
			FQ.Pack(EQ16.Comb(gq, d2[len(d2)-32:len(d2)-16], d2[:len(d2)-32])))
	}
	round(17, ent)
	x.locked = true
	p.Round(18, x.flds(18), [][]byte{nil}, S, !holder)
	if holder {
		x.load(19, d1[s0:s0+2816], d1[len(d1)-8-x.mac[0]:], d2[2816*x.Kc:])
	}
}

// Return: vals[h][n] is slot h of polynomial n
func (k *Packed) ret(side, slots []int, vals [][]uint64) map[int][]byte {
	out, m := map[int][]byte{}, len(side)
	if vals == nil {
		return out
	}
	for pj, j := range side {
		w := make([][]uint64, m)
		for r := range w {
			pts := append([]int{}, slots...)
			for pi, i := range side {
				if rank(pi, r, m) < k.f {
					pts = append(pts, k.idx[i])
				}
			}
			w[r] = lagr(FP, pts, k.idx[j])[:len(slots)]
		}
		var v []uint64
		for n := range vals[0] {
			if rank(pj, n, m) >= k.f {
				v = append(v, dot(FP, w[n%m], vals, n))
			}
		}
		out[j] = FP.Pack(v)
	}
	return out
}

func (y *BC) packed() {
	c, k, S := y.c, y.pk, y.S
	off := make([][]uint64, k.kappa)
	var vs E8
	for rd := 1; rd <= 18; rd++ {
		fl := y.flds(rd)
		m := c.Recv(rd, fl, S, func(i int) bool { return rd == 18 && !has(y.H, i) })
		own, give, gi := map[int][]byte{}, map[int][]byte{}, 0
		switch {
		case rd == 1:
			y.round12(1, m)
		case rd == 2:
			own = y.round12(2, m)
			for a, d := range k.d {
				rows := rowsOf(m.ent[0], &fl[0], S, a)
				for _, j := range d.side {
					acc := make([]uint64, d.cnt)
					for _, i := range S {
						v := make([]uint64, d.n)
						for n := range v {
							if d.corrects(i, j, n) {
								v[n], rows[i] = rows[i][0], rows[i][1:]
							}
						}
						extract(d.F, acc, k.wd, k.idx[i], v)
					}
					var v []uint64
					for n := range acc {
						if rank(d.pos[j], n/k.wd, len(d.side)) < d.op {
							v = append(v, acc[n])
						}
					}
					give[j] = append(give[j], d.F.Pack(v)...)
				}
			}
			rows := rowsOf(m.ent[0], &fl[0], S, 3)
			for h := range off {
				off[h] = make([]uint64, k.wd*k.nz())
				for _, i := range S {
					v := make([]uint64, k.nz())
					for n := 0; n < len(v) && h > 0; n++ {
						v[n] = rows[i][(k.kappa-1)*n+h-1]
					}
					extract(FP, off[h], k.wd, k.idx[i], v)
				}
			}
		case rd <= 11:
			if rd == 7 {
				gi = 1
			}
			if rd == 4 {
				y.runAudit(fl, m)
			}
			o, _ := fitAt(FP, k.pts(S), rowsOf(m.ent[gi], &fl[gi], S, 0), k.m-1, k.sl)
			for h := range o {
				for j := range o[h] {
					o[h][j] = addP(o[h][j], off[h][k.maskNo(rd, j, y.live)])
				}
			}
			var toW [][]uint64
			switch rd {
			case 3:
				y.yrnd = m.sum(&fl[2], 2)[0]
				own[3] = y.salt2
				for h := range o {
					ri := signsOf(func() []uint64 {
						v := make([]uint64, k.R)
						for i := range v {
							v[i] = 1
						}
						return v
					}(), o[h])
					o[h] = append(batchInvP(ri), ri...)
				}
			case 5:
				a := make([]uint64, k.c*k.kappa)
				for u := 0; u < 11*y.K; u++ {
					for h := range o {
						copy(a[k.c*h:], o[h][k.c*u:k.c*u+k.c])
					}
					hadamard(a)
					for h := range o {
						copy(o[h][k.c*u:], a[k.c*h:k.c*h+k.c])
					}
				}
			case 6:
				toW = [][]uint64{make([]uint64, k.kappa*k.b)}
				for a, p := range y.live {
					z := make([]uint64, 2816)
					for g := range z {
						q, h := k.crd(a, g)
						z[g] = o[h][q]
					}
					yp := addVec(FQ, roundVec(z), y.yrnd[2816*p:])
					y.att = append(y.att, &Attempt{ypub: yp, wpub: y.A.bar(yp)})
				}
				for h := range o {
					for q := 0; q < k.b; q++ {
						toW[0][k.kappa*q+h] = o[h][q]
					}
					o[h] = o[h][k.b:]
				}
			case 7:
				var wp []uint64
				for _, a := range y.att {
					wp = append(wp, a.wpub...)
				}
				own[2] = FQ.Pack(wp)
			case 11:
				var v []uint64
				for j := range o[0] {
					for h := range o {
						v = append(v, o[h][j])
					}
				}
				own[1], o = FP.Pack(v), nil
				for a, t := range y.att {
					t.void = k.chosen(a, v) < 0
				}
			}
			give = k.ret(S, k.sl, o)
			for j, b := range k.ret(y.H, []int{0}, toW) {
				give[j] = append(give[j], b...)
			}
		default:
			if _, s, _ := k.tests(rd, &fl[0], m.ent[0], vs); rd == 12 {
				vs = s
			}
		}
		to := S
		if rd == 18 {
			to = y.H
		}
		c.Send(rd, fl, m, S, to, own, map[int]map[int][]byte{gi: give})
	}
	y.load(19)
}
