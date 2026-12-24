package main

import (
	"bytes"
	"slices"
)

// Helped Moulin, from specs/moulin-helped.md and moulin-helped-bytes.md: committee, stored tags, key generation and resharing.

const suiteH = "moulin-h-1"

func (w *World) suite() string {
	if w.helped {
		return suiteH
	}
	return "moulin-m-1"
}
func (c *Committee) helped() bool { return c.bound > 0 }
func (c *Committee) n0() int      { return max(c.T, 2*c.bound+1) }
func (c *Committee) suite() []byte {
	if c.helped() {
		return []byte(suiteH)
	}
	return []byte("moulin-m-1")
}
func (w *World) committeeH(T, N, f, mu0 int) *Committee {
	b := cat([]byte{byte(T), byte(N), 72, byte(f)}, w.committee(T, N, mu0).b[3:])
	return &Committee{T, N, mu0, b, Hash("cohort", b), f}
}
func readHelped(b []byte) *Committee {
	T, N, f := int(b[0]), int(b[1]), int(b[3])
	if T < 2 || T > N || N > 128 || f < 1 || f > T-1 || 2*f+1 > N || len(b) != 4+1568*N+96 {
		fail("Admit: sizes of the description")
	}
	return &Committee{T, N, int(b[len(b)-1]), b, Hash("cohort", b), f}
}
func readSigners(b []byte, c *Committee, S []int) (W []int) {
	if len(b) != 1+c.T || int(b[0]) != c.T {
		fail("Admit: not T signers")
	}
	for n, i := range b[1:] {
		if !has(S, int(i)) || (n > 0 && i <= b[n]) {
			fail("Admit: W does not rise within S")
		}
		W = append(W, int(i))
	}
	return
}

// ---------- lists of elements ----------

// byCoef turns a whole list of elements of degree d into one by coefficient
func byCoef(d int, v []uint64) []uint64 {
	n, o := len(v)/d, make([]uint64, len(v))
	for i, x := range v {
		o[n*(i%d)+i/d] = x
	}
	return o
}
func whole(d int, v []uint64) []uint64 { return byCoef(len(v)/d, v) }
func scale(F Field, s uint64, v []uint64) []uint64 {
	o := make([]uint64, len(v))
	for i := range v {
		o[i] = F.Mul(s, v[i])
	}
	return o
}
func (e Ext) at(v []uint64, i int) []uint64 { return v[e.D*i : e.D*i+e.D] }

// times multiplies each element of a whole list by a
func (e Ext) times(a, list []uint64) (o []uint64) {
	for i := 0; i < len(list)/e.D; i++ {
		o = append(o, e.Mul(a, e.at(list, i))...)
	}
	return
}

// powers is the sum of r^(j+1) times element j of a whole list
func (e Ext) powers(r, list []uint64) []uint64 {
	acc := make([]uint64, e.D)
	for j := len(list)/e.D - 1; j >= 0; j-- {
		acc = e.Mul(addVec(e.F, acc, e.at(list, j)), r)
	}
	return acc
}

// ---------- MACs on stored shares ----------
var tx = [2]Ext{EP8, EQ16}
var keyLen, storedLen = [2]int{2944, 1280}, [2]int{5912, 2608}

// blocks lists x_0, x_1, ... whole
func blocks(key, x0 []uint64) []uint64 { return append(append([]uint64{}, x0...), key...) }

// stepOne forms the two terms of step 1 of Algorithm 4 from a1, b1, m1, a2, b2, m2
func stepOne(m int, el []uint64, L uint64) []uint64 {
	X := tx[m]
	o := subVec(X.F, X.Mul(X.at(el, 0), X.at(el, 1)), X.at(el, 2))
	return scale(X.F, L, append(o, subVec(X.F, X.Mul(X.at(el, 3), X.at(el, 4)), X.at(el, 5))...))
}

func tagFld(step int, set []int, blind bool) []Fld {
	form := []Vec{vp(8), vq(16)}
	if step == 3 && blind {
		form = slices.Repeat(form, 3)
	} else if step == 3 {
		form = slices.Repeat(form, 2)
	}
	name := map[int]string{2: "coin", 3: "tag key", 4: "tag gap", 5: "tag test"}[step]
	return []Fld{{Route: Echo, Name: []byte(name), Senders: set, Recv: others(set), Form: same(form...)}}
}

// tagOpen makes Fit on each vector of a step, and Tags on the last
func (r *Run) tagOpen(step int, f *Fld, ent map[int][]byte, set []int, deg int) (o [][]uint64) {
	for a, v := range f.Form(set[0]) {
		o = append(o, r.mustFit(v.F, ent, f, set, a, deg, string(f.Name)))
		if step == 5 && slices.Max(o[a]) != 0 {
			fail("Tags")
		}
	}
	return
}

// tagTest runs steps 2 to 5 of Algorithm 4 on the share k. el holds a1, b1, m1, a2, b2, m2, sums the sums of step 1 and coin
// the share of r. In a resharing dealt holds the dealt values up to the blind, which is their last element.
func (p *Party) tagTest(round func(step int, ent []byte) [][]uint64, k, el, sums, coin [2][]uint64, dealt *[2][]uint64) {
	both := func(f func(m int, X Ext) []uint64) []byte {
		return cat(FP.Pack(f(0, tx[0])), FQ.Pack(f(1, tx[1])))
	}
	r := round(2, both(func(m int, X Ext) []uint64 { return coin[m] }))
	ent := cat(both(func(m int, X Ext) []uint64 { return subVec(X.F, X.at(k[m][keyLen[m]:], 1), X.at(el[m], 0)) }),
		both(func(m int, X Ext) []uint64 {
			return subVec(X.F, X.powers(r[m], blocks(k[m][:keyLen[m]], X.at(k[m][keyLen[m]:], 0))), X.at(el[m], 1))
		}))
	if dealt != nil {
		ent = cat(ent, both(func(m int, X Ext) []uint64 {
			n := len(dealt[m]) - X.D
			return X.Comb(r[m], dealt[m][n:], dealt[m][:n])
		}))
	}
	o := round(3, ent)
	c := func(m, n int) []uint64 { return addVec(tx[m].F, tx[m].at(el[m], 3*n+2), tx[m].at(sums[m], n)) }
	o3 := round(4, both(func(m int, X Ext) []uint64 {
		o1, o2 := o[m], o[2+m]
		d := addVec(X.F, X.Mul(o1, addVec(X.F, o2, X.at(el[m], 1))), X.Mul(o2, X.at(el[m], 0)))
		d = subVec(X.F, addVec(X.F, d, c(m, 0)), X.powers(r[m], whole(X.D, k[m][keyLen[m]+2*X.D:])))
		return subVec(X.F, d, X.at(el[m], 4))
	}))
	round(5, both(func(m int, X Ext) []uint64 { return addVec(X.F, X.Mul(o3[m], X.at(el[m], 3)), c(m, 1)) }))
}

// ---------- key generation ----------
func (g *KG) helpedFlds(rd int) []Fld {
	switch {
	case !g.helped:
	case rd == 24:
		return []Fld{{Route: Sum, Senders: g.S, Form: same(vp(1301+2968), vq(1301+1328))}}
	case rd >= 28 && rd <= 31:
		return tagFld(rd-26, g.S, false)
	case rd == 32:
		return []Fld{emptyEcho("stored", g.S, g.S)}
	}
	return nil
}

// tagTerms is what round 24 gains. more holds x_0, the MAC key, the masks of the tags, and the elements of Algorithm 4.
func tagTerms(m int, key, more []uint64, L uint64) []uint64 {
	X := tx[m]
	t := byCoef(X.D, X.times(X.at(more, 1), blocks(key, X.at(more, 0))))
	t = scale(X.F, L, subVec(X.F, t, more[2*X.D:]))
	return append(t, stepOne(m, more[2*X.D+len(t):], L)...)
}

// tagged completes the share, runs rounds 28 to 31 and takes the name
func (g *KG) tagged(p *Party, sh *Share, more [2][]uint64, diff []uint64, d [][]uint64) {
	k := [2][]uint64{sh.kP, sh.kQ}
	var el, sums, coin [2][]uint64
	for m, X := range tx {
		n := keyLen[m] + X.D
		tags := addVec(X.F, d[m][1301:1301+n], more[m][2*X.D:])
		if m == 1 {
			tags = addVec(FQ, tags, byCoef(X.D, X.times(X.at(more[m], 1), blocks(diff, make([]uint64, X.D)))))
		}
		k[m] = slices.Concat(k[m], more[m][:2*X.D], tags)
		el[m], sums[m] = more[m][2*X.D+n:], d[m][1301+n:]
		coin[m] = X.at(el[m], 6)
	}
	p.tagTest(func(step int, ent []byte) [][]uint64 {
		fl := g.flds(26 + step)
		return g.tagOpen(step, &fl[0], p.Round(26+step, fl, [][]byte{ent}, g.S, false).ent[0], g.S, g.f)
	}, k, el, sums, coin, nil)
	sh.kP, sh.kQ, sh.name = k[0], k[1], p.th
}

// ---------- resharing ----------
func (g *RS) helpedFlds(rd int) []Fld {
	switch {
	case !g.helped || rd == 1 || rd == 3:
		return nil
	case rd == 2:
		return []Fld{g.dk.fld()}
	case rd == 4:
		return []Fld{{Route: Sum, Senders: g.S, Form: same(vp(5912), vq(2608))}, {Route: Sum, Senders: g.Nw, Form: same(vp(16), vq(32))}}
	case rd <= 8:
		return tagFld(rd-3, g.Nw, true)
	}
	return []Fld{emptyEcho("stored", g.Nw, g.Nw)}
}

// oldEnd is the round of an old party's last message
func (g *RS) oldEnd() int {
	if g.sealed {
		return 6
	}
	return 4
}
func (g *RS) places(rd int) []int {
	if rd <= g.oldEnd() {
		return g.all
	}
	return g.Nw
}

// move runs rounds 2 to 9 of Algorithm 5; old is nil at a new party
func (g *RS) move(h *Host, p *Party, old, pub *Share, nc *Committee) *Share {
	e, own, zero := p.dealOut(g.dk)
	R := p.Round(2, g.flds(2), [][]byte{e}, g.all, false)
	y := p.dealIn(g.dk, R.ent[0], own)
	p.rk = nil
	p.Round(3, g.flds(3), [][]byte{nil}, g.all, false)
	var e4 []byte
	for m, F := range fields {
		if old != nil {
			v := make([]uint64, storedLen[m])
			extract(F, v, g.dk.wd, g.idx[p.me], zero[m])
			v = subVec(F, scale(F, p.weight(F, g.S), [2][]uint64{old.kP, old.kQ}[m]), v)
			p.latePad(F, v, g.S)
			e4 = append(e4, F.Pack(v)...)
		} else {
			v := stepOne(m, y[m][storedLen[m]:], p.weight(F, g.Nw[:2*g.f2+1]))
			p.latePad(F, v, g.Nw)
			e4 = append(e4, F.Pack(v)...)
		}
	}
	if old != nil {
		for rd := 4; rd <= g.oldEnd(); rd++ {
			p.Round(rd, g.flds(rd), [][]byte{e4, nil}, g.all, rd == g.oldEnd())
		}
		return nil
	}
	R = p.Round(4, g.flds(4), [][]byte{nil, e4}, g.all, false)
	var k, el, sums, coin, dealt [2][]uint64
	for m, X := range tx {
		k[m], el[m], sums[m] = addVec(X.F, R.sum[0][m], y[m]), y[m][storedLen[m]:], R.sum[1][m]
		coin[m], dealt[m] = X.at(el[m], 7), y[m][:storedLen[m]+7*X.D]
	}
	p.tagTest(func(step int, ent []byte) [][]uint64 {
		fl := g.flds(3 + step)
		return g.tagOpen(step, &fl[0], p.Round(3+step, fl, [][]byte{ent}, g.places(3+step), false).ent[0], g.Nw, g.f2)
	}, k, el, sums, coin, &dealt)
	sh := &Share{name: p.th, com: nc, i: g.idx[p.me], rho: pub.rho, t: pub.t, kP: k[0], kQ: k[1], keys: make([][]byte, nc.N+1)}
	for _, j := range without(g.Nw, p.me) {
		sh.keys[g.idx[j]] = p.k[j]
	}
	h.store(sh)
	h.old = bytes.Clone(pub.name)
	p.Round(9, g.flds(9), [][]byte{nil}, g.Nw, false)
	return sh
}
func (g *RS) moveCoord(c *Coord) {
	for rd := 1; rd <= 9; rd++ {
		fl := g.flds(rd)
		m := c.Recv(rd, fl, g.places(rd), func(i int) bool { return rd == g.oldEnd() && i < g.nOld })
		if rd >= 5 && rd <= 8 && !lax {
			g.tagOpen(rd-3, &fl[0], m.ent[0], g.Nw, g.f2)
		}
		c.Send(rd, fl, m, g.places(rd), g.places(rd+1), nil, nil)
	}
}
