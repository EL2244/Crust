package main

import "bytes"

type RS struct {
	*Run
	S, Nw, all []int
	f2         int
	dp, dk     *Deal
	helped     bool
}

func (g *RS) flds(rd int) []Fld {
	if f := g.helpedFlds(rd); f != nil {
		return f
	}
	two := same(vp(16), vq(32))
	switch rd {
	case 1:
		return []Fld{{Route: List, Senders: g.all, Form: same(raw(64))}, {Route: Hand, Senders: g.S, Recv: others(g.Nw), Form: same(raw(1568))},
			{Route: Hand, Senders: g.Nw, Recv: others(g.all), Form: same(raw(1568))}}
	case 2:
		return []Fld{g.dp.fld(), g.dk.fld()}
	case 3:
		return []Fld{emptyEcho("dealt", g.all, g.all)}
	case 4:
		return []Fld{{Route: Sum, Senders: g.S, Form: same(vp(2960), vq(1312))}}
	case 5:
		return []Fld{{Route: Echo, Name: []byte("coin"), Senders: g.S, Recv: others(g.all), Form: two}}
	case 6:
		return []Fld{{Route: Echo, Name: []byte("rows"), Senders: g.all, Recv: others(g.Nw), Form: two}}
	}
	return []Fld{emptyEcho("stored", g.Nw, g.Nw)}
}

var rx = [2]Ext{EP16, EQ32}

func (g *RS) coins(ent map[int][]byte) (c [2][]uint64) {
	f := g.flds(5)[0]
	for m, F := range fields {
		c[m] = g.mustFit(F, ent, &f, g.S, m, g.f, "coin")
	}
	return
}
func (g *RS) agree(ent map[int][]byte, c [2][]uint64, d [][]uint64) {
	f := g.flds(6)[0]
	for m, F := range fields {
		n := len(d[m]) - rx[m].D
		a := subVec(F, g.mustFit(F, ent, &f, g.S, m, g.f, "old rows"), g.mustFit(F, ent, &f, g.Nw, m, g.f2, "new rows"))
		if !bytes.Equal(F.Pack(a), F.Pack(rx[m].Comb(c[m], d[m][n:], d[m][:n]))) {
			fail("Agree")
		}
	}
}

func (h *Host) reshare(w *World, p *Party, isNew bool) *Share {
	task := <-p.in
	adm := h.admit(task, isNew)
	mu, old, pub, nc := h.mu, adm.sh, adm.sh, adm.nc
	g := newRS(pub, adm.S, nc, h.sealed)
	if !bytes.Equal(task, g.task()) {
		panic("admitted another task")
	}
	p.Run = g.Run
	if isNew {
		old, p.me = nil, g.nOld+adm.me-1
	} else {
		p.me = placeIn(adm.S, adm.me)
	}
	seed := func(n uint64) []byte { return w.seed("reshare", mu, 2*w.c+n) }
	ek := func(j int) []byte {
		if j < g.nOld {
			return pub.com.ek(g.idx[j])
		}
		return nc.ek(g.idx[j])
	}
	to, nw := g.Nw, 0
	if old == nil {
		to, nw = without(g.all, p.me), 1
	} else {
		for _, j := range without(g.S, p.me) {
			p.k[j] = old.keys[g.idx[j]]
		}
	}
	var nonce, sv []byte
	var coins func(int) []byte
	if g.sealed {
		nonce, sv = sealedDraw(h.hedge, 3, nw, 0, seed(0), h.ek())
		coins = func(j int) []byte {
			return readN(PRF(sv, "sealed coins", g.task(), p.num(p.me), p.num(j), ek(j)), 32)
		}
	} else {
		nonce = readN(Src(seed(1), 1), 64)
		s := Src(seed(0), 0)
		coins = func(int) []byte { return readN(s, 32) }
	}
	cts, ks := p.encaps(to, ek, coins)
	R := p.Round(1, g.flds(1), [][]byte{nonce, pick(cts, to), pick(cts, to)}, g.all, false)
	got := R.ent[2]
	for j, c := range R.ent[1] {
		got[j] = c
	}
	p.pairKeys(h.dk, Hash("task", g.parts...), cts, ks, got)
	if old != nil {
		p.runKeys(without(g.all, p.me))
	} else {
		p.runKeys(g.S)
	}
	if g.helped {
		return g.move(h, p, old, pub, nc)
	}
	e1, o1, _ := p.dealOut(g.dp)
	e2, o2, zero := p.dealOut(g.dk)
	R = p.Round(2, g.flds(2), [][]byte{e1, e2}, g.all, false)
	sp, sk := p.dealIn(g.dp, R.ent[0], o1), p.dealIn(g.dk, R.ent[1], o2)
	p.Round(3, g.flds(3), [][]byte{nil}, g.all, false)
	var e4, e5, e6 []byte
	k := sk
	if old != nil {
		k = [2][]uint64{append(append([]uint64{}, old.kP...), sp[0][16:]...), append(append([]uint64{}, old.kQ...), sp[1][32:]...)}
		for m, F := range fields {
			v, L := make([]uint64, len(k[m])), p.weight(F, g.S)
			extract(F, v, g.dk.wd, g.idx[p.me], zero[m])
			for n := range v {
				v[n] = F.Sub(F.Mul(L, k[m][n]), v[n])
			}
			p.latePad(F, v, g.S)
			e4 = append(e4, F.Pack(v)...)
			e5 = append(e5, F.Pack(sp[m][:rx[m].D])...)
		}
	}
	d := p.Round(4, g.flds(4), [][]byte{e4}, g.all, false).sum[0]
	c := g.coins(p.Round(5, g.flds(5), [][]byte{e5}, g.all, false).ent[0])
	for m, F := range fields {
		n := len(k[m]) - rx[m].D
		e6 = append(e6, F.Pack(rx[m].Comb(c[m], k[m][n:], k[m][:n]))...)
	}
	R = p.Round(6, g.flds(6), [][]byte{e6}, g.all, old != nil)
	if old != nil {
		return nil
	}
	g.agree(R.ent[0], c, d)
	sh := &Share{name: p.th, com: nc, i: g.idx[p.me], rho: pub.rho, t: pub.t, kP: addVec(FP, k[0][:2944], d[0]), kQ: addVec(FQ, k[1][:1280], d[1]), keys: make([][]byte, nc.N+1)}
	for _, j := range without(g.Nw, p.me) {
		sh.keys[g.idx[j]] = p.k[j]
	}
	h.store(sh)
	p.Round(7, g.flds(7), [][]byte{nil}, g.Nw, false)
	return sh
}

func newRS(pub *Share, old []int, nc *Committee, sealed bool) *RS {
	m := len(old)
	r := &Run{kind: 3, idx: append(append([]int{}, old...), seq(1, nc.N+1)...), nOld: m, f: pub.com.f(), sealed: sealed}
	set := []byte{byte(m)}
	for _, i := range old {
		set = append(set, u16(i)...)
	}
	r.parts = [][]byte{pub.com.suite(), u8(3), u8(0), pub.com.h, set, pub.name, nc.h, keyHash(pub.rho, pub.t)}
	if sealed {
		r.parts = append(r.parts, []byte("sealed"))
	}
	g := &RS{Run: r, S: seq(0, m), Nw: seq(m, m+nc.N), all: seq(0, m+nc.N), f2: nc.f()}
	g.dp = &Deal{"plain", g.S, g.S, g.S, r.f, m - r.f, [2]int{32, 64}}
	g.dk = &Deal{"kept", g.S, g.Nw, g.Nw, g.f2, m - r.f, [2]int{2960, 1312}}
	if g.helped = pub.com.helped(); g.helped {
		g.dk.n = [2]int{5912 + 64, 2608 + 128}
	}
	return g
}

func (w *World) reshare(sh []*Share, old []int, nc *Committee) []*Share {
	w.c++
	pub, m := sh[old[0]], len(old)
	g := newRS(pub, old, nc, w.sealed)
	r := g.Run
	var mach []int
	for _, i := range old {
		mach = append(mach, pub.com.mu0+i-1)
	}
	mach = append(mach, seq(nc.mu0, nc.mu0+nc.N)...)
	n := newNet(w.prefix+"reshare", mach)
	w.lie.set(n)
	out := make([]*Share, len(mach))
	var done []chan struct{}
	for _, i := range g.all {
		p, h := &Party{k: map[int][]byte{}}, w.host(mach[i])
		h.appr = append(h.appr, &Approval{kind: 3, isNew: i >= m, desc: nc.b, name: pub.name, old: pub.com.b, rho: pub.rho, t: pub.t})
		done = append(done, start(p, n, i, func() { out[i] = h.reshare(w, p, i >= m) }, nil))
	}
	guard(n, done, func() {
		c := newCoord(r, n)
		if c.open(g.task(), g.all); g.helped {
			g.moveCoord(c)
			return
		}
		var d [][]uint64
		var co [2][]uint64
		for rd := 1; rd <= 7; rd++ {
			G, to, fl := g.all, g.all, g.flds(rd)
			if rd == 7 {
				G = g.Nw
			}
			if rd >= 6 {
				to = g.Nw
			}
			ms := c.Recv(rd, fl, G, func(i int) bool { return rd == 6 && i < m })
			switch rd {
			case 4:
				d = ms.sum(&fl[0], 0)
			case 5:
				co = g.coins(ms.ent[0])
			case 6:
				g.agree(ms.ent[0], co, d)
			}
			c.Send(rd, fl, ms, G, to, nil, nil)
		}
	})
	n.report()
	if out[m] != nil {
		same32("new name", out[m].name)
		same32("new share 1", shake256(out[m].bytes(), 32))
	}
	return append([]*Share{nil}, out[m:]...)
}
