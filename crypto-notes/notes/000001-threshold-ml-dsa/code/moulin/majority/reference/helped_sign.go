package main

import (
	"bytes"
	"slices"
)

// Helped Moulin: sets of a batch, the deposit and the four-round phase.

var KP, KQ = Ext{FP, 4, 7}, Ext{FQ, 8, 5}

const four, six = 1, 2

// setSigners adds W to the task and fixes holders and rounders; w is 0 in a plain batch
func (b *Batch) setSigners(signers []int, w int) {
	part, T := []byte{byte(len(signers))}, len(signers)
	for _, i := range signers {
		part, b.W = append(part, byte(i)), append(b.W, placeIn(b.idx, i))
	}
	b.parts = append(b.parts, part)
	if b.kappa > 0 {
		b.H = slices.Clone(b.W)
		for _, p := range b.S {
			if len(b.H) < w && !has(b.W, p) {
				b.H = append(b.H, p)
			}
		}
		slices.Sort(b.H)
	}
	b.D = b.H[:2*b.f+1]
	b.mac = [2]int{4 + 1284*b.K, 1536 + (8+8*T)*b.K}
}

// Mac is the one-time material of an attempt and its part of the term
type Mac struct {
	phi, a, phiW, keys []uint64 // whole
	row, cover         []uint64 // by coefficient
	w, verdicts        []uint64
}

// Side is what a party of the additive sharing holds for the batch
type Side struct {
	delta, deltaW []uint64
	gamma         []uint64 // the term of the 128 products with Gamma
	slots         []byte   // the slots of the opened difference of the key's entry
}

func (b *Batch) termFld() []Fld {
	var helpers []int
	for _, p := range b.H {
		if !has(b.W, p) {
			helpers = append(helpers, p)
		}
	}
	return []Fld{{Route: Tell, Senders: helpers, Form: same(vp(512+2788*b.K), vq((8+8*len(b.W))*b.K))}}
}

// keep cuts a term into its parts
func (s *Side) keep(att []*Attempt, vP, vQ []uint64) {
	s.gamma, vP = vP[:512], vP[512:]
	n := len(vQ) / len(att)
	for a, t := range att {
		t.mac.row, t.mac.cover = vP[2788*a:][:1508], vP[2788*a+1508:][:1280]
		t.mac.w, t.mac.verdicts = vQ[n*a:][:8], vQ[n*a+8:][:n-8]
	}
}

// onBase lists d times each value of the base field, by coefficient
func onBase(d, v []uint64) (o []uint64) {
	for _, c := range d {
		o = append(o, scale(FP, c, v)...)
	}
	return
}
func (e Ext) inner(a, b []uint64) []uint64 {
	s := make([]uint64, e.D)
	for i := 0; i < len(a)/e.D; i++ {
		s = addVec(e.F, s, e.Mul(e.at(a, i), e.at(b, i)))
	}
	return s
}

// deposit is Algorithm 1
func (x *BP) deposit(rd int, ss [11][]uint64, mP, mQ []uint64) {
	p, n := x.p, 8+8*len(x.W)
	s := &Side{delta: mP[:4], deltaW: mQ[:1536], slots: FP.Pack(slices.Concat(ss[:]...))}
	vP, vQ := onBase(s.delta, x.sh.kP[2816:2944]), []uint64{}
	for a, t := range x.att {
		u, v := mP[4+1284*a:], mQ[1536+n*a:]
		t.mac = &Mac{phi: u[:4], a: u[4:1284], phiW: v[:8], keys: v[8:n]}
		row, w := make([]uint64, 1508), make([]uint64, 8)
		if !t.void {
			row, w = onBase(s.delta, append(slots(t.u), t.kept...)), KQ.inner(s.deltaW, x.A.bar(t.yhat))
		}
		vP = slices.Concat(vP, row, byCoef(4, KP.times(t.mac.phi, t.mac.a)))
		vQ = slices.Concat(vQ, w, byCoef(8, KQ.times(t.mac.phiW, t.mac.keys)))
	}
	vP, vQ = scale(FP, p.weight(FP, x.D), vP), scale(FQ, p.weight(FQ, x.D), vQ)
	cx := Hash("mask", p.rid, s.slots)
	p.padOn(cx, FP, vP, x.H)
	p.padOn(cx, FQ, vQ, x.H)
	if has(x.W, p.me) {
		x.side = s
		s.keep(x.att, vP, vQ)
	} else {
		for _, t := range x.att {
			t.mac = nil
		}
	}
	p.Round(rd, x.termFld(), [][]byte{cat(FP.Pack(vP), FQ.Pack(vQ))}, x.H, true)
}

// deposit keeps the sum of the helpers' terms; the coordinator's share of all other values is 0
func (y *BC) deposit(rd int) {
	fl, T := y.termFld(), len(y.W)
	m := y.c.Recv(rd, fl, y.H, func(int) bool { return true })
	v := [][]uint64{make([]uint64, 512+2788*y.K), make([]uint64, (8+8*T)*y.K)}
	if fl[0].Senders != nil {
		v = m.sum(&fl[0], 0)
	}
	zero := func(n int) []uint64 { return make([]uint64, n) }
	for _, t := range y.att {
		t.mac = &Mac{phi: zero(4), a: zero(1280), phiW: zero(8), keys: zero(8 * T)}
		t.u, t.kept, t.yhat = zero(256), zero(121), zero(2816)
	}
	y.side = &Side{delta: zero(4), deltaW: zero(1536)}
	y.side.keep(y.att, v[0], v[1])
}

// readKind cuts the kind from a request. A helper takes no phase of four rounds.
func (x *BP) readKind(r [][]byte) (rest, kind [][]byte) {
	if len(r) != 4 || len(r[3]) != 1 || (r[3][0] != four && r[3][0] != six) {
		fail("Fresh: kind")
	}
	if r[3][0] == four && !has(x.W, x.p.me) {
		fail("Fresh: four rounds at a helper")
	}
	return r[:3], r[3:]
}

// approved: the string of a key file comes from the share of the batch, and a helper needs no approval
func (x *BP) approved(M []byte) {
	if len(M) > 0 && M[0] == 255 && !bytes.Equal(M, fileMessage(reportOf(x.sh, x.h.old))) {
		fail("Fresh: not the string of the own key file")
	}
	if has(x.W, x.p.me) && !x.h.msgs[string(cat(keyHash(x.rho, x.t), M))] {
		fail("Fresh: message not approved")
	}
}

// Four holds the public values of a four-round phase
type Four struct {
	*Phase
	wh, ow, o map[int][]uint64
}

func (h *Four) flds(rd int) []Fld {
	n := len(h.I)
	size := [][2]int{1: {0, 1536}, 2: {1, 8}, 3: {4, 8 * len(h.W)}, 4: {1280, 0}}[rd]
	return []Fld{{Route: Sum, Senders: h.W, Form: same(vp(size[0]*n), vq(size[1]*n))}}
}

// after takes the sums of a round and gives the public values that the next context hashes
func (h *Four) after(rd int, sum [][]uint64, slots []byte) (pub []byte) {
	switch rd {
	case 1:
		var left []int
		for n, a := range h.I {
			h.wh[a] = sum[1][1536*n:][:1536]
			k := h.pc.pick(h.mu, addVec(FQ, h.wh[a], h.att[a].wpub))
			if k == nil {
				h.att[a].mac = nil
				continue
			}
			h.picks[a], left, pub = k, append(left, a), append(pub, byte(a))
			cc := make([]uint64, 128)
			for j := range cc {
				cc[j] = modP(k.cc[j])
			}
			for _, c := range k.c {
				pub = append(pub, byte((FQ.Centre(c)+3)%3))
			}
			pub = cat(pub, FP.Pack(cc), FQ.Pack(h.wh[a]))
		}
		h.I = left
		return cat(pub, slots)
	case 2:
		pub = FP.Pack(sum[0])
		for n, a := range h.I {
			h.v[a], h.ow[a] = sum[0][n], KQ.at(sum[1], n)
			for j := 0; j < 120; j++ {
				pub = append(pub, map[bool]byte{true: 1}[admitted(h.v[a], j)])
			}
		}
		return cat(pub, FQ.Pack(sum[1]))
	}
	for n, a := range h.I {
		h.o[a] = KP.at(sum[0], n)
	}
	return FP.Pack(sum[0])
}

// share is the additive share of a round with no pad, at the weights LP and LQ; gam and s1 are shares of the key
func (h *Four) share(rd int, s *Side, LP, LQ uint64, gam, s1 []uint64) (vP, vQ []uint64) {
	for _, a := range h.I {
		t, k := h.att[a], h.picks[a]
		m := t.mac
		switch rd {
		case 1:
			vQ = append(vQ, scale(FQ, LQ, h.A.bar(t.yhat))...)
		case 2:
			vP = append(vP, mulP(LP, k.v(t.kept[0], t.u, gam)))
			vQ = append(vQ, subVec(FQ, m.w, scale(FQ, LQ, addVec(FQ, KQ.inner(s.deltaW, h.wh[a]), m.phiW)))...)
		case 3:
			dv, db, D := make([]uint64, 4), make([]uint64, 4), scale(FP, LP, s.delta)
			for c := range dv {
				row := m.row[377*c:][:377]
				dv[c] = k.v(row[256], unslots(row[:256]), s.gamma[128*c:])
				for j := 0; j < 120; j++ {
					if admitted(h.v[a], j) {
						db[c] = addP(db[c], row[257+j])
					}
				}
			}
			d := addVec(FP, subVec(FP, dv, scale(FP, h.v[a], D)), KP.Mul([]uint64{0, 1, 0, 0}, subVec(FP, db, D)))
			vP = append(vP, subVec(FP, d, scale(FP, LP, m.phi))...)
			vQ = append(vQ, addVec(FQ, m.verdicts, byCoef(8, KQ.times(h.ow[a], scale(FQ, LQ, m.keys))))...)
		case 4:
			z := scale(FQ, LQ, addVec(FQ, cmul(k.c, s1), t.yhat))
			vP = append(vP, addVec(FP, addVec(FP, z, m.cover), byCoef(4, KP.times(h.o[a], scale(FP, LP, m.a))))...)
			t.mac = nil
		}
	}
	return
}
func newFour(h *Phase) *Four {
	return &Four{h, map[int][]uint64{}, map[int][]uint64{}, map[int][]uint64{}}
}

// four is Algorithm 2 after Fresh
func (x *BP) four(p *Party, ph *Phase) {
	h, cx, T, pos := newFour(ph), p.th, len(x.W), slices.Index(x.W, p.me)
	LP, LQ, pass := p.weight(FP, x.W), p.weight(FQ, x.W), true
	for rd := 1; rd <= 4 && len(h.I) > 0; rd++ {
		vP, vQ := h.share(rd, x.side, LP, LQ, x.sh.kP[2816:], x.sh.kQ[:1280])
		p.padOn(cx, FP, vP, x.W)
		p.padOn(cx, FQ, vQ, x.W)
		kept := slices.Clone(vQ)
		for k := pos; rd == 3 && k < len(vQ); k += T {
			vQ[k] = 0
		}
		if !pass {
			clear(vP)
		}
		R := p.Round(rd, h.flds(rd), [][]byte{cat(FP.Pack(vP), FQ.Pack(vQ))}, x.W, rd == 4)
		if rd == 4 {
			return
		}
		sum := R.sum[0]
		for k := pos; rd == 3 && k < len(kept); k += T {
			pass = pass && addQ(sum[1][k], kept[k]) == 0 // Verdict
		}
		cx = Hash("mask", cx, h.after(rd, sum, x.side.slots), cat(FP.Pack(sum[0]), FQ.Pack(sum[1])))
	}
}

// total is the sum of a field with the coordinator's own share
func (c *Coord) total(M *Msgs, f *Fld, i int) [][]uint64 {
	v := M.sum(f, i)
	for a, x := range c.add {
		v[a] = addVec(fields[a], v[a], x)
	}
	return v
}

// four is Algorithm 3 up to Assemble; it gives the last sums modulo q
func (y *BC) four(c *Coord, ph *Phase) []uint64 {
	h := newFour(ph)
	for rd := 1; len(h.I) > 0; rd++ {
		fl := h.flds(rd)
		m := c.Recv(rd, fl, y.W, never)
		vP, vQ := h.share(rd, y.side, 0, 0, make([]uint64, 128), make([]uint64, 1280))
		c.add = [][]uint64{vP, vQ}
		if falseSum != nil {
			falseSum(rd, c.add)
		}
		sum := c.total(m, &fl[0], 0)
		if rd == 4 {
			for i := range sum[0] {
				sum[0][i] %= Q
			}
			lastFour = m
			return sum[0]
		}
		c.Send(rd, fl, m, y.W, y.W, nil, nil)
		h.after(rd, sum, nil)
	}
	c.afterLast(y.W)
	return nil
}

// for the own tests: a lie of the coordinator, and the messages of the last round
var falseSum func(rd int, add [][]uint64)
var lastFour *Msgs
