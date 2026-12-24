package main

import (
	"bytes"
	"crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/sha3"
	"fmt"
	"math/big"
	"strings"
)

type World struct {
	name   string
	prefix string
	sealed bool
	helped bool
	lie    *Lie // in the next resharing
	c      uint64
	hosts  map[int]*Host
	meter  *sha3.SHAKE // helped Moulin: one hash of all tries of a key generation
	state  *State      // sections 9 and 10, carried through the failures of a world
}

func (w *World) seed(purpose string, mu int, n uint64) []byte {
	return shake256(cat([]byte("harness/seed"), u64(n), []byte(fmt.Sprintf("%s/%s/%d", w.name, purpose, mu))), 64)
}
func (w *World) kem(mu int) *mlkem.DecapsulationKey1024 {
	dk, err := mlkem.NewDecapsulationKey1024(w.seed("kem", mu, 0))
	if err != nil {
		panic(err)
	}
	return dk
}

type Committee struct {
	T, N, mu0 int
	b, h      []byte
	bound     int // the f of helped Moulin, else 0
}

func (w *World) committee(T, N, mu0 int) *Committee {
	b := []byte{byte(T), byte(N), 97}
	for i := 0; i < N; i++ {
		b = append(b, w.kem(mu0+i).EncapsulationKey().Bytes()...)
	}
	b = append(b, bytes.Repeat([]byte{byte(mu0)}, 96)...)
	return &Committee{T, N, mu0, b, Hash("cohort", b), 0}
}
func (c *Committee) ek(i int) []byte { return c.b[len(c.b)-96-1568*(c.N-i+1):][:1568] }
func (c *Committee) f() int {
	if c.helped() {
		return c.bound
	}
	return (c.T - 1) / 2
}

type Share struct {
	name   []byte
	com    *Committee
	i      int
	rho    []byte
	t      []uint64
	kP, kQ []uint64
	keys   [][]byte // by index, from 1
}

func (s *Share) bytes() []byte {
	var ks []byte
	for i := 1; i <= s.com.N; i++ {
		if i == s.i {
			ks = append(ks, make([]byte, 64)...)
		} else {
			ks = append(ks, s.keys[i]...)
		}
	}
	b := enc(s.name, s.com.b, u8(s.i), s.rho, FQ.Pack(s.t), FP.Pack(s.kP), FQ.Pack(s.kQ), ks)
	return append(b, Hash("record", b)...)
}

func Src(seed []byte, u uint64) *sha3.SHAKE { return XOF("source", seed, nil, u64(u)) }

// the one draw of the sealed layer
func sealedDraw(hedge []byte, kind, nw int, per uint64, seed, ek []byte) (nonce, sv []byte) {
	dr := readN(PRF(hedge, "sealed draw", []byte{byte(kind), byte(nw)}, u64(per), seed), 64)
	return readN(PRF(dr, "sealed nonce", ek, u64(per)), 64), readN(PRF(dr, "sealed secret", ek, u64(per)), 64)
}

type Mat struct {
	hat  [6][5]Poly     // NTT domain modulo q
	coef [6][5]Poly     // coefficients modulo q
	sl   [6][5][]uint64 // slots modulo P of the centred coefficients
}

func expand(rho []byte, withP bool) *Mat {
	m := &Mat{hat: ExpandA(rho)}
	for r := range m.hat {
		for s := range m.hat[r] {
			m.coef[r][s] = INTTq(m.hat[r][s])
			if withP {
				v := make([]uint64, 256)
				for i := range v {
					v[i] = modP(FQ.Centre(m.coef[r][s][i]))
				}
				m.sl[r][s] = slots(v)
			}
		}
	}
	return m
}

// A applied to the first 1280 values modulo q
func (m *Mat) apply(y []uint64) []uint64 {
	var h [5]Poly
	for s := range h {
		h[s] = NTTq(Poly(y[256*s : 256*s+256]))
	}
	var o []uint64
	for r := 0; r < 6; r++ {
		var a Poly
		for s := range h {
			a = padd(a, pmulNTT(m.hat[r][s], h[s]))
		}
		a = INTTq(a)
		o = append(o, a[:]...)
	}
	return o
}
func (m *Mat) bar(y []uint64) []uint64 {
	o := m.apply(y)
	for i := range o {
		o[i] = addQ(o[i], y[1280+i])
	}
	return o
}
func keyHash(rho []byte, t []uint64) []byte {
	return Hash("key", rho, FQ.Pack(t), Hash("image", FQ.Pack(expand(rho, false).apply(t))))
}
func pkOf(rho []byte, t []uint64) []byte {
	var t1 [6]Poly
	for i := range t {
		t1[i/256][i%256], _ = Power2Round(t[i])
	}
	return pkEncode(rho, t1)
}

// whether an aligned block of 32 coefficients of an encapsulation key is zero (blank keys in specs/definitions.md)
func blank(ek []byte) bool {
	for o := 0; o+48 <= len(ek)-32; o += 48 {
		if bytes.Equal(ek[o:o+48], make([]byte, 48)) {
			return true
		}
	}
	return false
}

// encapsulate to the places in to, in this order
func (p *Party) encaps(to []int, ek func(int) []byte, coins func(j int) []byte) (cts, ks map[int][]byte) {
	cts, ks = map[int][]byte{}, map[int][]byte{}
	for _, j := range to {
		e, err := mlkem.NewEncapsulationKey1024(ek(j))
		if err != nil || blank(ek(j)) {
			fail("key")
		}
		k, ct, err := mlkemtest.Encapsulate1024(e, coins(j))
		if err != nil {
			panic(err)
		}
		cts[j], ks[j] = ct, k
	}
	return
}
func (p *Party) pairKeys(dk *mlkem.DecapsulationKey1024, cx []byte, cts, ks, got map[int][]byte) {
	for j := range cts {
		kj, err := dk.Decapsulate(got[j])
		if err != nil {
			fail("ciphertext")
		}
		lo, hi := cts[j], got[j]
		if j < p.me {
			lo, hi = hi, lo
		}
		k := readN(PRF(ks[j], "pair", p.part(p.me), p.part(j), cx, lo, hi), 64)
		xorInto(k, readN(PRF(kj, "pair", p.part(j), p.part(p.me), cx, lo, hi), 64))
		p.k[j] = k
	}
}
func pick(m map[int][]byte, order []int) []byte {
	var o []byte
	for _, j := range order {
		o = append(o, m[j]...)
	}
	return o
}

var kgSum = map[int]int{4: 5764, 5: 5758, 6: 4540, 7: 31, 8: 12, 9: 6, 10: 6, 11: 2, 12: 84, 13: 40, 14: 20, 15: 8, 16: 2}

type KG struct {
	*Run
	S, D   []int
	dw, do *Deal
	helped bool
}

func newKG(com *Committee, sealed bool) *KG {
	set := []byte{byte(com.N)}
	r := &Run{kind: 1, nOld: 999, f: com.f(), sealed: sealed}
	for i := 1; i <= com.N; i++ {
		set = append(set, byte(i))
		r.idx = append(r.idx, i)
	}
	r.parts = [][]byte{com.suite(), u8(1), u8(0), com.h, set, nil}
	if sealed {
		r.parts = append(r.parts, []byte("sealed"))
	}
	g := &KG{Run: r, S: seq(0, com.N), D: seq(0, 2*r.f+1)}
	g.dw = &Deal{"plain", g.D, g.D, g.D, r.f, r.f + 1, [2]int{30984 + 6151 + 6912, 16}}
	g.do = &Deal{"kept", g.D, g.S, g.D, r.f, r.f + 1, [2]int{10147 + 8, 1301 + 16}}
	if g.helped = com.helped(); g.helped {
		g.do.n = [2]int{10147 + 3024 + 8, 1301 + 1440 + 16}
	}
	return g
}
func (g *KG) flds(rd int) []Fld {
	S, all := g.S, others(g.S)
	if f := g.helpedFlds(rd); f != nil {
		return f
	}
	switch rd {
	case 1:
		return []Fld{{Route: List, Senders: S, Form: same(raw(64))}, {Route: Hand, Senders: S, Recv: all, Form: same(raw(1568))}}
	case 2:
		return []Fld{g.dw.fld(), g.do.fld()}
	case 3:
		return []Fld{{Route: Sum, Senders: g.D, Form: same(vp(30984))}, emptyEcho("dealt", S, S)}
	case 24:
		return []Fld{{Route: Sum, Senders: S, Form: same(vp(1301), vq(1301))}}
	case 25:
		return []Fld{{Route: Echo, Name: []byte("omega"), Senders: S, Recv: all, Form: same(vp(12))}}
	case 26:
		return []Fld{{Route: Spread, Name: []byte("Tz"), Senders: S, Recv: all, Form: same(vp(1536))}}
	case 27:
		return []Fld{{Route: Echo, Name: []byte("T"), Senders: S, Recv: all, Form: same(vp(ceil(1536, g.f+1)), vp(2), vp(21), vq(21))}}
	case 28:
		return []Fld{emptyEcho("stored", S, S)}
	}
	return []Fld{{Route: Sum, Senders: g.D, Form: same(vp(kgSum[rd]))}}
}

// second half of the first round of OpenLong: the values Q(j)
func (p *Party) openSymbols(f *Fld, R *Rep, mine []uint64, S []int) []uint64 {
	F := f.Form(p.me)[0].F
	var rows [][]uint64
	for _, s := range S {
		if s == p.me {
			rows = append(rows, symbols(F, mine, p.f, p.idx[p.me]))
		} else {
			v, _ := F.Unpack(R.ent[0][s], ceil(len(mine), p.f+1))
			rows = append(rows, v)
		}
	}
	v, ok := fit0(F, p.pts(S), rows, p.f)
	if !ok {
		fail("Fit on symbols")
	}
	return v
}
func (r *Run) readLong(F Field, ent map[int][]byte, f *Fld, S []int, n int) []uint64 {
	v, ok := fitCoef(F, r.pts(S), rowsOf(ent, f, S, 0), r.f, n)
	if !ok {
		fail("Fit on listed symbols")
	}
	return v
}
func rhoOf(sd []uint64) []byte {
	x := new(big.Int)
	for i := 9; i >= 0; i-- {
		x.Mul(x, bigP()).Add(x, new(big.Int).SetUint64(sd[i]))
	}
	b := x.Mod(x, new(big.Int).Lsh(big.NewInt(1), 256)).FillBytes(make([]byte, 32))
	for i := 0; i < 16; i++ {
		b[i], b[31-i] = b[31-i], b[i]
	}
	return b
}
func mulV(F Field, V [][]byte, x []uint64) []uint64 {
	o := make([]uint64, 21)
	for l := range o {
		for i, b := range V[l] {
			o[l] = F.Add(o[l], F.Mul(F.FromInt(int64(b)-128), x[i]))
		}
	}
	return o
}
func addVec(F Field, a, b []uint64) []uint64 {
	o := make([]uint64, len(a))
	for i := range a {
		o[i] = F.Add(a[i], b[i])
	}
	return o
}
func subVec(F Field, a, b []uint64) []uint64 {
	o := make([]uint64, len(a))
	for i := range a {
		o[i] = F.Sub(a[i], b[i])
	}
	return o
}
func toQ(d []uint64) []uint64 {
	o := make([]uint64, len(d))
	for i := range d {
		o[i] = modQ(FP.Centre(d[i]))
	}
	return o
}
func tieV(rid []byte, sd []uint64) [][]byte {
	var V [][]byte
	for l := 0; l < 21; l++ {
		V = append(V, readN(XOF("tie", rid, FP.Pack(sd), u16(l)), 1280))
	}
	return V
}

// Key and Tie on the entries of round 27
func (g *KG) lastTests(ent map[int][]byte, V [][]byte, d [][]uint64) []uint64 {
	f := g.flds(27)[0]
	tt := g.readLong(FP, ent, &f, g.S, 1536)
	b := g.mustFit(FP, ent, &f, g.S, 1, g.f, "bits")
	a := g.mustFit(FP, ent, &f, g.S, 2, g.f, "tie")
	aq := g.mustFit(FQ, ent, &f, g.S, 3, g.f, "tie q")
	if b[0] != 1 || b[1] != 1 {
		fail("Key: bits")
	}
	for i := range tt {
		if tt[i] >= Q<<20 {
			fail("Key: range")
		}
		tt[i] %= Q
	}
	l := subVec(FQ, toQ(subVec(FP, a, d[0][1280:])), mulV(FQ, V, toQ(d[0][:1280])))
	r := addVec(FQ, addVec(FQ, aq, mulV(FQ, V, d[1])), d[1][1280:])
	for i := range l {
		if l[i] != r[i] {
			fail("Tie")
		}
	}
	return tt
}

const cubeE, cubeS = 3661460056747, 15615747618011

func gOf(b int) uint64 {
	if b < 5 {
		return 5
	}
	return 20
}

func goodOf(bits []uint64) []int {
	var good []int
	for c, b := range bits {
		if b > 1 {
			fail("no bit")
		}
		if b == 1 {
			good = append(good, c)
		}
	}
	if len(good) < 2 {
		fail("Key: fewer than two good candidates")
	}
	return good
}

func (h *Host) keygen(w *World, p *Party) *Share {
	task := <-p.in
	adm := h.admit(task, false)
	mu, com, g := h.mu, adm.com, newKG(adm.com, h.sealed)
	if !bytes.Equal(task, g.task()) {
		panic("admitted another task")
	}
	p.Run, p.me = g.Run, adm.me-1
	seed := func(n uint64) []byte { return w.seed("keygen", mu, 3*w.c+n) }
	S, oth := g.S, without(g.S, p.me)
	ek := func(j int) []byte { return com.ek(j + 1) }
	var nonce, sv []byte
	var coins func(int) []byte
	if g.sealed {
		nonce, sv = sealedDraw(h.hedge, 1, 0, 0, seed(0), h.ek())
		coins = func(j int) []byte {
			return readN(PRF(sv, "sealed coins", g.task(), p.num(p.me), p.num(j), ek(j)), 32)
		}
	} else {
		nonce = readN(Src(seed(1), 1), 64)
		s := Src(seed(0), 0)
		coins = func(int) []byte { return readN(s, 32) }
	}
	cts, ks := p.encaps(oth, ek, coins)
	R := p.Round(1, g.flds(1), [][]byte{nonce, pick(cts, oth)}, S, false)
	p.pairKeys(h.dk, com.h, cts, ks, R.ent[1])
	if has(g.D, p.me) {
		p.runKeys(oth)
	} else {
		p.runKeys(g.D)
	}
	e1, o1, _ := p.dealOut(g.dw)
	e2, o2, _ := p.dealOut(g.do)
	R = p.Round(2, g.flds(2), [][]byte{e1, e2}, S, false)
	sw, so := p.dealIn(g.dw, R.ent[0], o1), p.dealIn(g.do, R.ent[1], o2)
	e := &Eng{Party: p, dealers: g.D, W: sw[0], Wq: sw[1], O: so[0], Oq: so[1], nW: 30984, nO: 5665}
	reveal := func(rd int, fin ...func()) {
		R := p.Round(rd, g.flds(rd), [][]byte{e.show(e.val, rd), nil}, S, false)
		e.shown(R.sum[0][0])
		for _, f := range fin {
			f()
		}
	}
	for _, a := range e.W[:30984] {
		e.rel(mNone, 0, a, a)
	}
	reveal(3)
	beta := signsOf(e.W, e.out)
	for i := range beta {
		beta[i] = bitOf(beta[i])
	}
	a := e.O[33 : 33+5632]
	for _, x := range a {
		e.rel(mW, 0, x, x)
	}
	e.pairs(beta[30720:])
	reveal(4)
	a2, pi := e.out[:5632], e.out[5632:]
	cand := func(c int) []uint64 { return beta[30720+44*c : 30720+44*c+44] }
	var cs []*cmp
	for c := 0; c < 6; c++ {
		cs = append(cs, newCmp(cand(c), pi[22*c:22*c+22], P))
	}
	for j := range a {
		e.rel(mNone, 0, a[j], a2[j])
	}
	reveal(5, e.lessStep(cs))
	s := make([]uint64, 2816)
	den := invP(subP(cubeS, mulP(cubeS, cubeS)))
	for j := range a {
		if e.out[j] == 0 {
			fail("cube is 0")
		}
		r := invP(powP(e.out[j], cubeE))
		t := mulP(subP(mulP(a[j], r), mulP(a2[j], mulP(r, r))), den)
		if j%2 == 0 {
			t = mulP(3, t)
		}
		s[j/2] = addP(s[j/2], t)
	}
	for _, x := range s {
		e.rel(mO, x)
	}
	for i := 0; i < 1536; i++ {
		e.rel(mO, number(beta[20*i:20*i+20]))
	}
	var sl [11][]uint64
	for b := range sl {
		sl[b] = slots(s[256*b : 256*b+256])
	}
	for k := 0; k < 128; k++ {
		var xy []uint64
		for b := range sl {
			xy = append(xy, mulP(gOf(b)*gOf(b), sl[b][k]), sl[b][255-k])
		}
		e.rel(mO, 0, xy...)
	}
	reveal(6, e.lessStep(cs))
	s, kappa := e.out[:2816], e.out[2816:4352]
	gs := make([]uint64, 256)
	for k := 0; k < 128; k++ {
		gs[k], gs[255-k] = e.out[4352+k], e.out[4352+k]
	}
	Gam := unslots(gs)[:128]
	var xy []uint64
	for j := 1; j < 128; j++ {
		x := mulP(Gam[j], invP(25))
		xy = append(xy, x, x)
	}
	e.rel(mW, 0, xy...)
	reveal(7, e.lessStep(cs))
	x := [2]uint64{mulP(Gam[0], invP(25)), e.out[0]}
	reveal(8, e.lessStep(cs))
	reveal(9, e.lessStep(cs))
	for _, c := range cs {
		e.rel(mNone, c.s[0].lt)
	}
	reveal(10)
	good := goodOf(e.out)
	for n := 0; n < 2; n++ {
		e.rel(mNone, addP(x[n], number(cand(good[n]))))
	}
	reveal(11)
	o, caps := e.out, [2]uint64{181888, 3184000000}
	cs = nil
	for n := 0; n < 2; n++ {
		c := good[n]
		cs = append(cs, newCmp(cand(c), pi[22*c:22*c+22], o[n]+1), newCmp(cand(c), pi[22*c:22*c+22], subP(o[n], caps[n])))
	}
	for rd := 12; rd <= 15; rd++ {
		reveal(rd, e.lessStep(cs))
	}
	for n := 0; n < 2; n++ {
		u, v := cs[2*n].s, cs[2*n+1].s
		lin := subP(u[0].lt, v[0].lt)
		if o[n] < caps[n] {
			lin = addP(lin, 1)
		}
		e.rel(mO, lin, u[0].eq, u[1].lt, negP(v[0].eq), v[1].lt)
	}
	reveal(16)
	tb := e.out
	e.check(17, 44305, 30984+6151, S)
	// round 24
	seed2 := seed(2)
	if g.sealed {
		seed2 = readN(PRF(sv, "sealed seed", p.th, p.num(p.me)), 64)
	}
	wk := readN(Src(seed2, 3), 64)
	var st [4]*sha3.SHAKE
	for u := range st {
		st[u] = XOF("draw", wk, []byte("wide"), u16(u))
	}
	vP, vQ := append(append([]uint64{}, s[:1280]...), e.O[:21]...), append([]uint64{}, e.Oq[:1301]...)
	LP, LQ := p.weight(FP, g.D), p.weight(FQ, g.D)
	for i := range vP {
		x := chain(readN(st[i%4], 13*16), 13, 0)
		vP[i] = subP(mulP(LP, vP[i]), modP(x))
		vQ[i] = subQ(modQ(x), mulQ(LQ, vQ[i]))
	}
	if g.helped {
		vP = append(vP, tagTerms(0, append(append([]uint64{}, s...), Gam...), e.O[10147:], LP)...)
		vQ = append(vQ, tagTerms(1, e.Oq[:1280], e.Oq[1301:], LQ)...)
	}
	p.latePad(FP, vP, S)
	p.latePad(FQ, vQ, S)
	d := p.Round(24, g.flds(24), [][]byte{cat(FP.Pack(vP), FQ.Pack(vQ))}, S, false).sum[0]
	s1q := addVec(FQ, addVec(FQ, e.Oq[:1280], toQ(d[0][:1280])), d[1])
	fl := g.flds(25)
	R = p.Round(25, fl, [][]byte{FP.Pack(e.O[21:33])}, S, false)
	sd := g.mustFit(FP, R.ent[0], &fl[0], S, 0, g.f, "sd")
	rho, V := rhoOf(sd), tieV(p.rid, sd)
	A := expand(rho, true)
	for b := 0; b < 5; b++ {
		sl[b] = slots(s[256*b : 256*b+256])
	}
	var tt []uint64
	for r := 0; r < 6; r++ {
		acc := make([]uint64, 256)
		for b := 0; b < 5; b++ {
			for k := range acc {
				acc[k] = addP(acc[k], mulP(A.sl[r][b][k], sl[b][k]))
			}
		}
		tt = append(tt, unslots(acc)...)
	}
	for i := range tt {
		tt[i] = addP(addP(tt[i], s[1280+i]), mulP(Q, kappa[i]))
	}
	fl = g.flds(26)
	R = p.Round(26, fl, [][]byte{FP.Pack(tt)}, S, false)
	sym := p.openSymbols(&fl[0], R, tt, S)
	R = p.Round(27, g.flds(27), [][]byte{cat(FP.Pack(sym), FP.Pack(tb), FP.Pack(addVec(FP, mulV(FP, V, s), e.O)),
		FQ.Pack(addVec(FQ, mulV(FQ, V, e.Oq), e.Oq[1280:])))}, S, false)
	t := g.lastTests(R.ent[0], V, d)
	sh := &Share{name: p.th, com: com, i: p.me + 1, rho: rho, t: t, kP: append(append([]uint64{}, s...), Gam...), kQ: s1q, keys: make([][]byte, com.N+1)}
	for j, k := range p.k {
		sh.keys[j+1] = k
	}
	last := 28
	if g.helped {
		g.tagged(p, sh, [2][]uint64{e.O[10147:], e.Oq[1301:]}, subVec(FQ, s1q, e.Oq), d)
		last = 32
	}
	h.store(sh)
	p.Round(last, g.flds(last), [][]byte{nil}, S, false)
	return sh
}

func (w *World) keygen(com *Committee) []*Share {
	for run := 0; run < 3; run++ {
		if sh, again := w.keygenRun(com, run); !again {
			return sh
		}
	}
	return make([]*Share, com.N+1)
}

func (w *World) keygenRun(com *Committee, run int) (shares []*Share, again bool) {
	w.c++
	g := newKG(com, w.sealed)
	n := newNet(w.prefix+"keygen", seq(com.mu0, com.mu0+com.N))
	if n.run = run; w.meter != nil {
		n.meter = w.meter
	}
	shares = make([]*Share, com.N+1)
	var done []chan struct{}
	for _, i := range g.S {
		p, h := &Party{k: map[int][]byte{}}, w.host(n.mach[i])
		h.appr = append(h.appr, &Approval{kind: 1, desc: com.b})
		done = append(done, start(p, n, i, func() { shares[i+1] = h.keygen(w, p) }, nil))
	}
	guard(n, done, func() {
		defer func() {
			if e := recover(); e != nil {
				f, ok := e.(failure)
				again = ok && strings.HasPrefix(f.why, "Key")
				panic(e)
			}
		}()
		c := newCoord(g.Run, n)
		c.open(g.task(), g.S)
		var d [][]uint64
		var V [][]byte
		for rd := 1; rd <= 28 || (g.helped && rd <= 32); rd++ {
			if rd == 17 {
				c.check(17, 44305, g.D, g.S)
				rd = 24
			}
			fl := g.flds(rd)
			m := c.Recv(rd, fl, g.S, never)
			switch rd {
			case 3:
				signsOf(m.sum(&fl[0], 0)[0], m.sum(&fl[0], 0)[0])
			case 5:
				for _, y := range m.sum(&fl[0], 0)[0][:5632] {
					if y == 0 {
						fail("cube is 0")
					}
				}
			case 10:
				goodOf(m.sum(&fl[0], 0)[0])
			case 24:
				d = m.sum(&fl[0], 0)
			case 25:
				V = tieV(c.rid, g.mustFit(FP, m.ent[0], &fl[0], g.S, 0, g.f, "sd"))
			case 26:
				g.mustFit(FP, m.ent[0], &fl[0], g.S, 0, g.f, "t")
			case 27:
				g.lastTests(m.ent[0], V, d)
			}
			if g.helped && rd >= 28 && rd <= 31 {
				g.tagOpen(rd-26, &fl[0], m.ent[0], g.S, g.f)
			}
			c.Send(rd, fl, m, g.S, g.S, nil, nil)
		}
	})
	n.report()
	return
}
