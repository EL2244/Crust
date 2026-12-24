package main

import (
	"bytes"
	"crypto/sha3"
	"fmt"
	"math/big"
	"math/bits"
	"sort"
)

type Batch struct {
	*Run
	com       *Committee
	K, Ka, Kc int
	S, H, D   []int  // all, holders, rounders
	W         []int  // the signers of helped Moulin
	mac       [2]int // its count of MAC values in each modulus
	kappa     int    // 0 in a plain batch
	rho       []byte
	t         []uint64
	A         *Mat
	dw, do    *Deal
	M         int
	n0        [2]int
	last      [2]int64
	pk        *Packed
}

func ditherParams(f int) (n0 [2]int, last [2]int64) {
	for p, s := range [2][2]int64{{20, 715 << 44}, {19, 925 << 41}} {
		sq := func(x int64) *big.Int { b := big.NewInt(x); return b.Mul(b, b) }
		t := sq(s[1])
		for i := 1; i <= int(s[0]); i++ {
			t.Add(t, sq(chainA[i]))
		}
		t.Add(t, big.NewInt(int64(f))).Div(t, big.NewInt(int64(f+1)))
		n := 0
		for n < 20 && t.Cmp(sq(chainA[n+1])) >= 0 {
			n++
			t.Sub(t, sq(chainA[n]))
		}
		sh := uint((t.BitLen()+1)/2 - 10)
		a := new(big.Int).Sqrt(t).Int64() >> sh << sh
		for sq(a).Cmp(t) < 0 {
			a += 1 << sh
		}
		n0[p], last[p] = n, a
	}
	return
}

func newBatch(sh *Share, idx []int, K, kappa, w int, sealed bool, signers ...int) *Batch {
	r := &Run{kind: 2, idx: idx, nOld: 999, f: sh.com.f(), sealed: sealed}
	set := []byte{byte(len(idx))}
	for _, i := range idx {
		set = append(set, byte(i))
	}
	b := &Batch{Run: r, com: sh.com, K: K, Ka: K, S: seq(0, len(idx)), H: seq(0, len(idx)), D: seq(0, 2*r.f+1), kappa: kappa, rho: sh.rho, t: sh.t}
	if kappa > 0 {
		r.kind, b.Ka, b.H = 4, max(4, K/4), seq(0, w)
	}
	r.parts = [][]byte{sh.com.suite(), u8(r.kind), u8(K), sh.com.h, set, sh.name}
	if sh.com.helped() {
		b.setSigners(signers, w)
	}
	if kappa > 0 {
		r.parts = append(r.parts, []byte{byte(kappa), byte(w)})
	}
	r.parts = append(r.parts, keyHash(sh.rho, sh.t))
	if sealed {
		r.parts = append(r.parts, []byte("sealed"))
	}
	b.Kc = K + b.Ka
	b.A = expand(sh.rho, false)
	b.n0, b.last = ditherParams(r.f)
	if kappa > 0 {
		b.pk = newPacked(b)
		return b
	}
	b.M = 72329 * K
	M1, M2 := sizeM(b.M)
	b.dw = &Deal{"plain", b.D, b.D, b.D, r.f, r.f + 1, [2]int{(62716+3981)*K + 8*(4+2*M1+2*M2), 16}}
	b.do = &Deal{"kept", b.D, b.S, b.D, r.f, r.f + 1, [2]int{6130*K + 2816 + b.mac[0] + 8, 5632*K + b.mac[1] + 16}}
	return b
}
func (b *Batch) partners(p int) []int {
	if b.kappa > 0 || has(b.D, p) {
		return without(b.S, p)
	}
	return b.D
}
func word(v Vec) Fld { return Fld{Route: Word, Form: same(v)} }
func (b *Batch) seedFld() Fld {
	return Fld{Route: Tell, Senders: b.D, Form: same(raw(192 * b.Kc))}
}

// the fields that end round 2
func (b *Batch) tail2() []Fld {
	var f []Fld
	if b.sealed {
		f = append(f, b.seedFld())
	}
	return append(f, Fld{Route: Tell, Senders: b.S, Form: func(s int) []Vec { return []Vec{raw(192 * len(b.partners(s)))} }}, word(raw(64)))
}
func (b *Batch) tail3() []Fld {
	return []Fld{emptyEcho("dealt", b.S, b.H), {Route: Tell, Senders: b.D, Form: same(vq(2816 * b.Kc))}, word(raw(64))}
}
func (b *Batch) tail4() []Fld {
	return []Fld{{Route: Tell, Senders: b.D, Form: same(raw(64 * b.Ka))}, {Route: Tell, Senders: b.H, Form: same(vp(40), vq(40))}}
}
func (b *Batch) loadFlds(second bool) []Fld {
	if second {
		return []Fld{{Route: Echo, Name: []byte("loaded"), Senders: b.H, Recv: others(b.H), Form: same(vp(ceil(2816, b.f+1)))}}
	}
	return []Fld{{Route: Spread, Name: []byte("load"), Senders: b.H, Recv: others(b.H), Form: same(vp(2816))}}
}

var plainSum = map[int]int{3: 62716, 4: 3136, 5: 3168, 6: 629, 7: 75, 8: 30, 9: 15, 10: 244}

func (b *Batch) flds(rd int) []Fld {
	if rd == 1 {
		f := []Fld{{Route: List, Senders: b.S, Form: same(raw(64))}}
		if !b.sealed {
			f = append(f, b.seedFld())
		}
		return f
	}
	if b.pk != nil {
		return b.pk.flds(rd)
	}
	if rd == 2 {
		return append([]Fld{b.dw.fld(), b.do.fld()}, b.tail2()...)
	}
	f := []Fld{{Route: Sum, Senders: b.D, Form: same(vp(plainSum[rd] * b.K))}}
	if rd == 3 {
		f = append(f, b.tail3()...)
	}
	if rd == 4 {
		f = append(append(f, b.tail4()...), word(vq(1536*b.K)))
	}
	return f
}

func lambda(g int) uint64 {
	if g%2816 < 1280 {
		return 196608
	}
	return 49152
}
func roundPQ(x uint64, g int, dt int64) uint64 {
	res := FP.Centre(subP(negP(mulP(Q, mulP(lambda(g), x))), modP(dt)))
	return addQ(modQ(dt), modQ(res))
}
func (b *Batch) dither(sd, rid, salt []byte, i, c int) []int64 {
	var o []int64
	for p, n := range [2]int{1280, 1536} {
		var st [4]*sha3.SHAKE
		for l := range st {
			st[l] = XOF("dither", sd, rid, salt, b.num(i), u16(c), u16(4*p+l))
		}
		buf := make([]byte, 16*(b.n0[p]+1))
		for k := 0; k < n; k++ {
			st[k%4].Read(buf)
			o = append(o, chain(buf, b.n0[p], b.last[p]))
		}
	}
	return o
}
func (b *Batch) seedHash(sd, nonce []byte, i, c int) []byte {
	return readN(XOF("seed", sd, nonce, b.num(i), u16(c)), 192)
}
func (b *Batch) audit(rid, salt []byte) (aud, live []int, rows []byte) {
	s := XOF("audit", rid, salt)
	live = seq(0, b.Kc)
	for r := 0; r < b.Ka; r++ {
		n := len(live)
		for miss := 0; ; miss++ {
			if miss == 1026 {
				fail("audit draw")
			}
			v := int(readN(s, 1)[0]) & (1<<bits.Len(uint(n)) - 1)
			if v < n {
				aud = append(aud, live[v])
				live = append(live[:v:v], live[v+1:]...)
				break
			}
		}
	}
	sort.Ints(aud)
	return aud, live, readN(s, 40*352*b.Ka)
}
func (b *Batch) rowBit(rows []byte, j, n int) bool { return rows[352*b.Ka*j+n/8]>>(n%8)&1 == 1 }

type Attempt struct {
	void, used bool
	x, u, kept []uint64 // u by slots
	yhat, wpub []uint64
	ypub       []uint64 // coordinator
	mac        *Mac     // helped Moulin
}

// BP is a party in a batch
type BP struct {
	*Batch
	p      *Party
	h      *Host
	ready  bool
	sh     *Share
	nonce  []byte
	sv     []byte
	seeds  []byte
	att    []*Attempt
	locked bool
	side   *Side // helped Moulin
}

func (x *BP) admit(w *World) {
	p := x.p
	task := <-p.in
	a := x.h.admit(task, false)
	if a.kind != 2 && a.kind != 4 {
		fail("no batch")
	}
	x.sh, x.Batch = a.sh, newBatch(a.sh, a.S, a.K, a.kappa, a.w, x.h.sealed, a.W...)
	if !bytes.Equal(task, x.task()) {
		panic("admitted another task")
	}
	p.Run, p.me = x.Run, placeIn(a.S, a.me)
	seed := w.seed("prepare", x.h.mu, w.c)
	if x.sealed {
		x.nonce, x.sv = sealedDraw(x.h.hedge, x.kind, 0, 0, seed, x.com.ek(a.me))
	} else {
		s := Src(seed, 2)
		x.nonce = readN(s, 64)
		if has(x.D, p.me) {
			x.seeds = readN(s, 64*x.Kc)
		}
	}
	for _, j := range without(x.S, p.me) {
		p.k[j] = x.sh.keys[x.idx[j]]
	}
}
func (x *BP) open() {
	p := x.p
	p.Round(1, x.flds(1), [][]byte{x.nonce, x.seedHashes()}, x.S, false)
	if x.sealed && !p.replay && has(x.D, p.me) {
		x.seeds = readN(PRF(x.sv, "sealed seed", p.th, p.num(p.me)), 64*x.Kc)
	}
	p.runKeys(x.partners(p.me))
}
func (x *BP) seedHashes() []byte {
	var o []byte
	for c := 0; c < len(x.seeds)/64; c++ {
		o = append(o, x.seedHash(x.seeds[64*c:64*c+64], x.nonce, x.p.me, c)...)
	}
	return o
}
func (x *BP) ent2() [][]byte {
	var e [][]byte
	if x.sealed {
		e = append(e, x.seedHashes())
	}
	var h []byte
	for _, j := range x.partners(x.p.me) {
		h = append(h, x.rkHash(x.p.rk[j], x.p.rid, x.p.me, j)...)
	}
	return append(e, h, nil)
}
func (x *BP) rounding(xh, yh []uint64, salt []byte) []byte {
	p := x.p
	if !has(x.D, p.me) {
		return nil
	}
	LP, LQ := p.weight(FP, x.D), p.weight(FQ, x.D)
	X := make([]uint64, len(xh))
	for i := range X {
		X[i] = mulP(LP, xh[i])
	}
	p.pad(FP, X, "round pad", 0, x.D)
	for c := 0; c < x.Kc; c++ {
		for g, d := range x.dither(x.seeds[64*c:64*c+64], p.rid, salt, p.me, c) {
			n := 2816*c + g
			X[n] = subQ(roundPQ(X[n], g, d), mulQ(LQ, yh[n]))
		}
	}
	p.pad(FQ, X, "field pad", 0, x.D)
	return FQ.Pack(X)
}
func (x *BP) auditEnt(xh, yh []uint64, salt []byte) (live []int, seeds, sums []byte) {
	aud, live, rows := x.audit(x.p.rid, salt)
	for _, c := range aud {
		if x.seeds != nil {
			seeds = append(seeds, x.seeds[64*c:64*c+64]...)
		}
	}
	if !has(x.H, x.p.me) {
		return live, seeds, nil
	}
	a, b := make([]uint64, 40), make([]uint64, 40)
	for n := 0; n < 2816*x.Ka; n++ {
		k := 2816*aud[n/2816] + n%2816
		lx := mulP(lambda(n), xh[k])
		for j := range a {
			if x.rowBit(rows, j, n) {
				a[j], b[j] = addP(a[j], lx), addQ(b[j], yh[k])
			}
		}
	}
	return live, seeds, cat(FP.Pack(a), FQ.Pack(b))
}
func (x *BP) disclose() []byte {
	p := x.p
	if x.locked || p.rk == nil {
		return nil
	}
	d := cat(x.seeds, pick(p.rk, x.partners(p.me)))
	if x.sealed {
		d, _ = p.seal(d, x.S, true, p.rid, "failed tag", "failed stream")
	}
	return d
}
func polySlots(v []uint64) [11][]uint64 {
	var s [11][]uint64
	for i := range s {
		s[i] = slots(v[256*i : 256*i+256])
	}
	return s
}
func (e *Eng) uRelations(xs [][]uint64, shat []uint64) {
	ss := polySlots(shat)
	for _, x := range xs {
		sx := polySlots(x)
		for k := 0; k < 256; k++ {
			var xy [22]uint64
			for i := 0; i < 11; i++ {
				xy[2*i], xy[2*i+1] = mulP(gOf(i), sx[i][k]), ss[i][255-k]
			}
			e.rel(mO, 0, xy[:]...)
		}
	}
}
func (x *BP) load(rd int, shat []uint64, mac ...[]uint64) {
	p := x.p
	d := subVec(FP, x.sh.kP[:2816], shat)
	fl := x.loadFlds(false)
	R := p.Round(rd, fl, [][]byte{FP.Pack(d)}, x.H, false)
	sym := p.openSymbols(&fl[0], R, d, x.H)
	fl = x.loadFlds(true)
	R = p.Round(rd+1, fl, [][]byte{FP.Pack(sym)}, x.H, false)
	ss := polySlots(x.readLong(FP, R.ent[0], &fl[0], x.H, 2816))
	for _, a := range x.att {
		if a.void {
			continue
		}
		sx := polySlots(a.x)
		u := append([]uint64{}, a.u...)
		for k := range u {
			for i := 0; i < 11; i++ {
				u[k] = addP(u[k], mulP(mulP(gOf(i), sx[i][k]), ss[i][255-k]))
			}
		}
		a.u = unslots(u)
	}
	if x.W != nil {
		x.deposit(rd+2, ss, mac[0], mac[1])
	}
	x.ready = true
}

var wt = [14]int64{3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430}
var wt2 = [14]int64{102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440}
var h44 [44][44]bool // true for -1

func init() {
	sq := map[int]bool{}
	for i := 1; i < 43; i++ {
		sq[i*i%43] = true
	}
	for a := 1; a < 44; a++ {
		for b := 0; b < 44; b++ {
			h44[a][b] = a != b && (b == 0 || !sq[((b-a)%43+43)%43])
		}
	}
}
func half(w int64) uint64 { return mulP(modP(w), inv2) }
func hadamard(v []uint64) {
	for h := 1; h < 256; h *= 2 {
		for i := 0; i < 256; i++ {
			if i&h == 0 {
				v[i], v[i+h] = addP(v[i], v[i+h]), subP(v[i], v[i+h])
			}
		}
	}
}
func paley(a int, at func(b int) uint64) uint64 {
	var s uint64
	for b := 0; b < 44; b++ {
		if h44[a][b] {
			s = subP(s, at(b))
		} else {
			s = addP(s, at(b))
		}
	}
	return s
}
func roundVec(z []uint64) []uint64 {
	o := make([]uint64, len(z))
	for g := range z {
		o[g] = roundPQ(z[g], g, 0)
	}
	return o
}
func firstGood(b0, b1 uint64) int {
	if b0 > 1 || b1 > 1 {
		fail("no bit")
	}
	if b0 == 1 {
		return 0
	}
	if b1 == 1 {
		return 1
	}
	return -1
}

func (x *BP) plain(w *World) {
	p, K, S := x.p, x.K, x.S
	x.open()
	e1, o1, _ := p.dealOut(x.dw)
	e2, o2, _ := p.dealOut(x.do)
	R := p.Round(2, x.flds(2), append([][]byte{e1, e2}, x.ent2()...), S, false)
	salt1 := R.word[len(R.word)-1]
	sw, so := p.dealIn(x.dw, R.ent[0], o1), p.dealIn(x.do, R.ent[1], o2)
	e := &Eng{Party: p, dealers: x.D, W: sw[0], Wq: sw[1], O: so[0], Oq: so[1], nW: 62716 * K, nO: 5632*K + 2816}
	xh, yh, shat := e.O[:5632*K], e.Oq[:5632*K], e.O[5632*K:5632*K+2816]
	reveal := func(rd int, fin func(), more ...[]byte) *Rep {
		R := p.Round(rd, x.flds(rd), append([][]byte{e.show(e.val, rd)}, more...), S, false)
		e.shown(R.sum[0][0])
		if fin != nil {
			fin()
		}
		return R
	}
	for _, a := range e.W[:62716*K] {
		e.rel(mNone, 0, a, a)
	}
	R = reveal(3, nil, nil, x.rounding(xh, yh, salt1), nil)
	sn := signsOf(e.W, e.out)
	live, seeds, sums := x.auditEnt(xh, yh, R.word[3])
	co := &Coins{e: e, n: K}
	for _, s := range sn[61952*K:] {
		co.b = append(co.b, bitOf(s))
	}
	inner := func(w *[14]int64, b, j int) uint64 {
		var s uint64
		for r := 0; r < 14; r++ {
			s = addP(s, mulP(half(w[r]), sn[11264*(22*b+r)+j]))
		}
		return s
	}
	for b := 0; b < K/4; b++ {
		for j := 0; j < 11264; j++ {
			var nb uint64
			for r := 14; r <= 20; r++ {
				nb = addP(nb, bitOf(sn[11264*(22*b+r)+j]))
			}
			e.rel(mW, 0, inner(&wt2, b, j), nb)
		}
	}
	R = reveal(4, co.step(0), seeds, sums, nil)
	wr, _ := FQ.Unpack(R.word[3], 1536*K)
	for b := 0; b < K/4; b++ {
		en := make([]uint64, 11264)
		for j := range en {
			en[j] = addP(inner(&wt, b, j), e.out[11264*b+j])
		}
		for u := 0; u < 44; u++ {
			hadamard(en[256*u : 256*u+256])
		}
		for j := range en {
			xp := paley(j/256, func(c int) uint64 { return en[256*c+j%256] })
			e.rel(mNone, negP(xh[2816*live[4*b+j/2816]+j%2816]), sn[11264*(22*b+21)+j], xp)
		}
	}
	reveal(5, co.step(1))
	var xs [][]uint64
	for a := 0; a < K; a++ {
		z, c := e.out[2816*a:2816*a+2816], live[a]
		xs = append(xs, addVec(FP, z, xh[2816*c:]))
		x.att = append(x.att, &Attempt{x: xs[a], yhat: yh[2816*c : 2816*c+2816], wpub: addVec(FQ, x.A.bar(roundVec(z)), wr[1536*a:])})
	}
	e.uRelations(xs, shat)
	reveal(6, co.step(2))
	for a := range x.att {
		x.att[a].u = e.out[256*a : 256*a+256]
	}
	for rd := 7; rd <= 9; rd++ {
		reveal(rd, co.step(rd-4))
	}
	for c := 0; c < 2*K; c++ {
		e.rel(mNone, co.good(c))
	}
	for c := 0; c < 2*K; c++ {
		for _, v := range co.kept(c) {
			e.rel(mO, v)
		}
	}
	reveal(10, nil)
	for a, t := range x.att {
		if g := firstGood(e.out[2*a], e.out[2*a+1]); g < 0 {
			t.void = true
		} else {
			t.kept = e.out[2*K+121*(2*a+g):][:121]
		}
	}
	e.lock = func() { x.locked = true }
	e.check(11, x.M, (62716+3981)*K, S)
	x.load(18, shat, e.O[len(e.O)-8-x.mac[0]:], e.Oq[5632*K:])
}

// BC is the coordinator of a batch
type BC struct {
	*Batch
	c            *Coord
	nonces       map[int][]byte
	seedH, rkH   map[int][]byte
	salt1, salt2 []byte
	yrnd         []uint64
	live         []int
	att          []*Attempt
	side         *Side     // helped Moulin: the sum of the helpers' terms
	found        *Findings // not nil once the batch has failed
}

func (y *BC) round12(rd int, m *Msgs) map[int][]byte {
	n := len(m.ent)
	if rd == 1 {
		y.nonces = m.ent[0]
		if !y.sealed {
			y.seedH = m.ent[1]
		}
		return nil
	}
	if y.sealed {
		y.seedH = m.ent[n-3]
	}
	y.rkH = m.ent[n-2]
	return map[int][]byte{n - 1: y.salt1}
}
func (y *BC) runAudit(fl []Fld, m *Msgs) {
	aud, live, rows := y.audit(y.c.rid, y.salt2)
	y.live = live
	e := make([]*big.Int, 2816*y.Ka)
	for i := range e {
		e[i] = new(big.Int)
	}
	F := &Findings{}
	for _, i := range y.D {
		for n, c := range aud {
			if !bytes.Equal(y.seedHash(m.ent[1][i][64*n:64*n+64], y.nonces[i], i, c), y.seedH[i][192*c:192*c+192]) {
				F.named = union(F.named, y.idx[i])
			}
		}
	}
	if F.any() {
		panic(F)
	}
	for _, i := range y.D {
		for n, c := range aud {
			sd := m.ent[1][i][64*n : 64*n+64]
			for g, d := range y.dither(sd, y.c.rid, y.salt1, i, c) {
				e[2816*n+g].Add(e[2816*n+g], big.NewInt(d))
			}
		}
	}
	phi := y.mustFit(FP, m.ent[2], &fl[2], y.H, 0, y.f, "audit")
	phq := y.mustFit(FQ, m.ent[2], &fl[2], y.H, 1, y.f, "audit q")
	pq := new(big.Int).Mul(bigP(), big.NewInt(int64(Q)))
	bound := big.NewInt(int64(8027 * 2816 * y.Ka * (2*y.f + 1)))
	bound.Mul(bound, bigP()).Mul(bound, bigP())
	for j := 0; j < 40; j++ {
		s, x := phq[j], new(big.Int)
		for n := range e {
			if y.rowBit(rows, j, n) {
				s = addQ(s, y.yrnd[2816*aud[n/2816]+n%2816])
				x.Sub(x, e[n])
			}
		}
		x.Add(x, new(big.Int).Mul(bigP(), big.NewInt(int64(s)))).Sub(x, new(big.Int).Mul(big.NewInt(int64(Q)), big.NewInt(int64(phi[j]))))
		x.Mod(x, pq)
		if new(big.Int).Lsh(x, 1).Cmp(pq) > 0 {
			x.Sub(x, pq)
		}
		if x.Mul(x, x).Mul(x, big.NewInt(500)).Cmp(bound) > 0 {
			fail("audit row %d", j)
		}
	}
}

// second round of OpenLong: an entry that differs from what the first round gives marks a cheater
func (r *Run) secondRound(F Field, vals []uint64, ent map[int][]byte, S []int) {
	fd := &Findings{}
	for _, j := range S {
		if !bytes.Equal(ent[j], F.Pack(symbols(F, vals, r.f, r.idx[j]))) {
			fd.named = append(fd.named, r.idx[j])
		}
	}
	if fd.any() {
		panic(fd)
	}
}
func (y *BC) load(rd int) {
	fl := y.loadFlds(false)
	m := y.c.Recv(rd, fl, y.H, never)
	v := y.mustFit(FP, m.ent[0], &fl[0], y.H, 0, y.f, "load")
	y.c.Send(rd, fl, m, y.H, y.H, nil, nil)
	fl = y.loadFlds(true)
	m = y.c.Recv(rd+1, fl, y.H, never)
	y.secondRound(FP, v, m.ent[0], y.H)
	y.c.Send(rd+1, fl, m, y.H, y.H, nil, nil)
	if y.W != nil {
		y.deposit(rd + 2)
		return
	}
	y.c.afterLast(y.H)
}
func (y *BC) plain() {
	c, K := y.c, y.K
	for rd := 1; rd <= 10; rd++ {
		fl := y.flds(rd)
		m := c.Recv(rd, fl, y.S, never)
		var own map[int][]byte
		switch rd {
		case 1, 2:
			own = y.round12(rd, m)
		case 3:
			signsOf(m.sum(&fl[0], 0)[0], m.sum(&fl[0], 0)[0])
			y.yrnd = m.sum(&fl[2], 2)[0]
			own = map[int][]byte{3: y.salt2}
		case 4:
			y.runAudit(fl, m)
			var wr []uint64
			for _, p := range y.live {
				wr = append(wr, y.A.bar(y.yrnd[2816*p:])...)
			}
			own = map[int][]byte{3: FQ.Pack(wr)}
		case 5:
			z := m.sum(&fl[0], 0)[0]
			for a, p := range y.live {
				yp := addVec(FQ, roundVec(z[2816*a:2816*a+2816]), y.yrnd[2816*p:])
				y.att = append(y.att, &Attempt{ypub: yp, wpub: y.A.bar(yp)})
			}
		case 10:
			z := m.sum(&fl[0], 0)[0]
			for a := 0; a < K; a++ {
				y.att[a].void = firstGood(z[2*a], z[2*a+1]) < 0
			}
		}
		c.Send(rd, fl, m, y.S, y.S, own, nil)
	}
	c.check(11, y.M, y.D, y.S)
	y.load(18)
}

// Algorithm 10; it ends by panic(*Findings) where a step stops
func (y *BC) replay(w *World) *Findings {
	c, F := y.c, &Findings{}
	rd := c.rd
	c.net.step = rd
	for _, p := range y.S {
		c.net.down(p, nil)
	}
	d := c.collect(y.S, F)
	if y.sealed {
		d = c.unseal(d, y.S, func(int) bool { return true }, c.rid, "failed stream", F)
	}
	for _, i := range y.S {
		n := 64 * len(y.partners(i))
		if has(y.D, i) {
			n += 64 * y.Kc
		}
		if b, ok := d[i]; ok && len(b) != n {
			F.named = append(F.named, y.idx[i])
		}
	}
	if F.any() {
		return F
	}
	xs := map[int]*BP{}
	for _, i := range y.S {
		x := &BP{Batch: y.Batch, p: &Party{Run: y.Run, me: i, replay: true, rk: map[int][]byte{}}, nonce: y.nonces[i]}
		b := d[i]
		if has(y.D, i) {
			x.seeds, b = b[:64*y.Kc], b[64*y.Kc:]
			if !bytes.Equal(x.seedHashes(), y.seedH[i]) {
				F.named = union(F.named, y.idx[i])
			}
		}
		for n, j := range y.partners(i) {
			x.p.rk[j] = b[64*n : 64*n+64]
			if !bytes.Equal(y.rkHash(x.p.rk[j], c.rid, i, j), y.rkH[i][192*n:192*n+192]) {
				F.named = union(F.named, y.idx[i])
			}
			if o := xs[j]; o != nil && !bytes.Equal(o.p.rk[i], x.p.rk[j]) {
				F.disputes = append(F.disputes, [2]int{y.idx[j], y.idx[i]})
			}
		}
		xs[i] = x
	}
	if F.any() {
		return F
	}
	n := newNet("replay", c.net.mach)
	n.quiet = true
	var done []chan struct{}
	for _, i := range y.S {
		done = append(done, start(xs[i].p, n, i, func() { xs[i].run(w) }, nil))
	}
	guard(n, done, func() {
		for r := 1; r <= rd && F.named == nil; r++ {
			for _, i := range y.S {
				b, ok := <-n.fromP[i]
				if !ok || (r > 1 && !bytes.Equal(parseMsg(c.flds[r], i, b, nil), c.gotMsg[r][i])) {
					F.named = append(F.named, y.idx[i])
				}
			}
			if F.named != nil {
				fmt.Printf("  replay: first difference in round %d\n", r)
			} else if r < rd {
				for _, i := range y.S {
					n.toP[i] <- c.sentRep[r][i]
				}
			}
		}
	})
	return F
}
func (x *BP) run(w *World) {
	if !x.p.replay {
		x.admit(w)
	}
	if x.pk != nil {
		x.packed(w)
	} else {
		x.plain(w)
	}
}

// Lie turns the low bit of one byte of machine 2's message in round rd
type Lie struct {
	rd int
	at func(n int) int
}

const liar = 2

func (l *Lie) set(n *Net) {
	if l != nil {
		n.tamper = func(step, place int, m []byte) []byte {
			if step == l.rd-1 && n.mach[place] == liar {
				m = append([]byte{}, m...)
				if len(m) > 0 {
					m[l.at(len(m))] ^= 1
				}
			}
			return m
		}
	}
}

// catch runs the coordinator's steps and gives what ended them
func catch(f func()) (F *Findings, t *failure) {
	defer func() {
		switch e := recover().(type) {
		case nil:
		case *Findings:
			F = e
		case failure:
			t = &e
		default:
			panic(e)
		}
	}()
	f()
	return
}

// findings sets the findings beside the vectors and runs Note and Choose
func (w *World) findings(name string, F *Findings, com *Committee) {
	if noPins {
		return
	}
	want := extra[name+" findings"]
	if F == nil && want == nil {
		return
	}
	met[name+" findings"] = true
	got := "none"
	if F != nil {
		got = F.String()
	}
	note(name+" findings", len(want) == 1 && got == want[0], got)
	if F == nil {
		return
	}
	if w.state == nil {
		w.state = newState(com.T, com.N)
	}
	fmt.Printf("  NOTE, empty state:   %s\n  NOTE, carried state: %s\n", newState(com.T, com.N).conclude(F), w.state.conclude(F))
}

func (w *World) batch(name string, sh []*Share, idx []int, K, kappa, hw int, lie *Lie, signers ...int) ([]*BP, *BC) {
	w.c++
	b := newBatch(sh[idx[0]], idx, K, kappa, hw, w.sealed, signers...)
	if w.sealed {
		same32(name+" task", enc(b.parts[:len(b.parts)-1]...))
	} else {
		same32(name+" task", b.task())
	}
	var mach []int
	for _, i := range idx {
		mach = append(mach, b.com.mu0+i-1)
	}
	n := newNet(w.prefix+name, mach)
	lie.set(n)
	var xs []*BP
	var done []chan struct{}
	for _, i := range b.S {
		x := &BP{p: &Party{k: map[int][]byte{}}, h: w.host(mach[i])}
		xs = append(xs, x)
		done = append(done, start(x.p, n, i, func() { x.run(w) }, x.disclose))
	}
	y := &BC{Batch: b, c: newCoord(b.Run, n), salt1: w.seed("strings", 0, 2*w.c), salt2: w.seed("strings", 0, 2*w.c+1)}
	guard(n, done, func() {
		F, t := catch(func() {
			y.c.open(b.task(), b.S)
			if b.pk != nil {
				y.packed()
			} else {
				y.plain()
			}
		})
		if y.found = F; t != nil {
			fmt.Printf("  %s: a test of the coordinator fails in round %d: %s\n", n.name, y.c.rd, t.why)
			if lastCheck := map[int]int{2: 16, 4: 17}[b.kind]; y.c.rd > lastCheck {
				y.found = &Findings{misfit: t.list}
			} else if F, _ := catch(func() { y.found = y.replay(w) }); F != nil {
				y.found = F
			}
		}
	})
	n.report()
	w.findings(n.name, y.found, b.com)
	return xs, y
}
