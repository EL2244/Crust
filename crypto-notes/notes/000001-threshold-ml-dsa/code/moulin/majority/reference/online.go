package main

import (
	"bytes"
	"crypto/mldsa"
	"encoding/hex"
	"fmt"
	"sort"
)

func rd14(w uint64) uint16 { return uint16(((w<<15 + Q) / (2 * Q)) & (1<<14 - 1)) }
func shift(a *Poly, e int) Poly {
	var o Poly
	for i, v := range a {
		if j := (i + e) % 512; j < 256 {
			o[j] = v
		} else {
			o[j-256] = negQ(v)
		}
	}
	return o
}

type Picker struct{ t [2][][]uint16 }

func newPicker(A *Mat) *Picker {
	p := &Picker{}
	for col, n := range [2]int{512, 16} {
		for e := 0; e < n; e++ {
			var row []uint16
			for r := 0; r < 6; r++ {
				for _, v := range shift(&A.coef[r][col], e) {
					row = append(row, rd14(v))
				}
			}
			p.t[col] = append(p.t[col], row)
		}
	}
	return p
}

type Pick struct {
	k  int
	w1 [6]Poly
	ct []byte
	c  Poly
	cc [128]int64
}

func (p *Picker) pick(mu []byte, w []uint64) *Pick {
	wt := make([]uint16, 1536)
	for i := range wt {
		wt[i] = rd14(w[i])
	}
	var sc [1024]int64
	for a := range sc {
		d := int64(a)
		if d > 512 {
			d = 1024 - d
		}
		if d > 390 {
			sc[a] = (d - 390) * (d - 390)
		}
	}
	score, ks := make([]int64, 8192), seq(0, 8192)
	for k := range score {
		a, b := p.t[0][k%512], p.t[1][k/512]
		var s int64
		for i, v := range wt {
			s += sc[(v+a[i]+b[i])&1023]
		}
		score[k] = s
	}
	sort.SliceStable(ks, func(i, j int) bool { return score[ks[i]] < score[ks[j]] })
	for _, k := range ks[:16] {
		o := &Pick{k: k}
		for i, v := range wt {
			o.w1[i/256][i%256] = uint64((v+p.t[0][k%512][i]+p.t[1][k/512][i]+512)&(1<<14-1)) / 1024
		}
		o.ct = shakeN(48, mu, w1Encode(o.w1))
		o.c = SampleInBall(o.ct)
		var s int64
		for j := range o.cc {
			for b := 0; b < 256; b++ {
				if a := b + j; a < 256 {
					o.cc[j] += FQ.Centre(o.c[a]) * FQ.Centre(o.c[b])
				} else {
					o.cc[j] -= FQ.Centre(o.c[a-256]) * FQ.Centre(o.c[b])
				}
			}
			if j > 0 {
				s += o.cc[j] * o.cc[j]
			}
		}
		if s <= 1250 {
			return o
		}
	}
	return nil
}
func admitted(v uint64, j int) bool {
	lo := uint64(j) << 37
	hi := min(lo+1<<37, P)
	up, dn := subP(v, lo), subP(v, hi-1)
	return 1341888974713 <= dn && dn <= up && up < 10705314658420
}

// Phase holds the public steps, which parties and coordinator both take
type Phase struct {
	*Batch
	att   []*Attempt
	I     []int
	M, mu []byte
	pc    *Picker
	picks map[int]*Pick
	v     map[int]uint64
}

func (h *Phase) flds(rd int) []Fld {
	n, f := len(h.I), Fld{Route: Echo, Senders: h.H, Recv: others(h.H)}
	switch rd {
	case 1:
		f = emptyEcho("sign", h.H, h.H)
	case 2:
		f.Route, f.Name, f.Form = Spread, []byte("w"), same(vq(1536*n))
	case 3:
		f.Name, f.Form = []byte("w listed"), same(vq(ceil(1536*n, h.f+1)))
	case 4:
		f.Name, f.Form = []byte("gv"), same(vp(n))
		for _, a := range h.I {
			for _, c := range h.picks[a].c {
				f.Name = append(f.Name, byte((FQ.Centre(c)+3)%3))
			}
		}
	case 5:
		f.Name, f.Form = []byte("acc"), same(vp(n))
	case 6:
		f.Route, f.Form = Tell, same(vq(1280*n))
	}
	return []Fld{f}
}
func (h *Phase) after(rd int, f *Fld, ent map[int][]byte) {
	var left []int
	switch rd {
	case 3:
		w := h.readLong(FQ, ent, f, h.H, 1536*len(h.I))
		for n, a := range h.I {
			if p := h.pc.pick(h.mu, addVec(FQ, h.att[a].wpub, w[1536*n:])); p != nil {
				h.picks[a] = p
				left = append(left, a)
			}
		}
		h.I = left
	case 4:
		for n, v := range h.mustFit(FP, ent, f, h.H, 0, h.f, "v") {
			h.v[h.I[n]] = v
		}
	case 5:
		for n, b := range h.mustFit(FP, ent, f, h.H, 0, h.f, "b") {
			if b == 1 {
				left = append(left, h.I[n])
			}
		}
		h.I = left
	}
}
func newPhase(b *Batch, att []*Attempt, pc *Picker, Ip, M []byte) *Phase {
	h := &Phase{Batch: b, att: att, M: M, pc: pc, picks: map[int]*Pick{}, v: map[int]uint64{}}
	for _, a := range Ip[1:] {
		h.I = append(h.I, int(a))
	}
	h.mu = shakeN(64, shakeN(64, pkOf(b.rho, b.t)), h.M)
	return h
}

// Fresh, step 0 of Algorithm 7
func (x *BP) fresh(req []byte) (Ip, M []byte, kind [][]byte) {
	r := denc(req)
	if x.W != nil {
		r, kind = x.readKind(r)
	}
	if len(r) != 3 || !x.ready || !bytes.Equal(r[0], x.p.rid) {
		fail("Fresh: form, or no such ready batch")
	}
	Ip, M = r[1], r[2]
	if len(Ip) < 2 || int(Ip[0]) != len(Ip)-1 {
		fail("Fresh: form of I")
	}
	if x.W != nil {
		x.approved(M)
	} else if own := x.h.own != nil && bytes.Equal(M, x.h.own); !own && (len(M) == 0 || M[0] == 255 || !x.h.msgs[string(cat(keyHash(x.rho, x.t), M))]) {
		fail("Fresh: message not approved")
	}
	for n, a := range Ip[1:] {
		if int(a) >= x.K || (n > 0 && a <= Ip[n]) || x.att[a].void || x.att[a].used {
			fail("Fresh: attempt %d", a)
		}
	}
	for _, a := range Ip[1:] {
		x.att[a].used = true
	}
	return
}
func cmul(c Poly, s []uint64) []uint64 {
	ch := NTTq(c)
	var o []uint64
	for i := 0; i < len(s); i += 256 {
		r := INTTq(pmulNTT(ch, NTTq(Poly(s[i:i+256]))))
		o = append(o, r[:]...)
	}
	return o
}

// v is the linear form of section 7.1 of the signing layer on E + r, u and Gamma
func (k *Pick) v(er uint64, u, gam []uint64) uint64 {
	var s uint64
	for j, c := range k.c {
		s = addP(s, mulP(modP(FQ.Centre(c)), u[j]))
	}
	for j, c := range k.cc {
		if j > 0 {
			c *= 2
		}
		s = addP(s, mulP(modP(c), gam[j]))
	}
	return subP(er, mulP(12, s))
}

func (x *BP) sign(p *Party, pc *Picker) {
	Ip, M, kind := x.fresh(<-p.in)
	h := newPhase(x.Batch, x.att, pc, Ip, M)
	p.th = Hash("sign", append([][]byte{p.th, Ip, h.M}, kind...)...)
	if kind != nil && kind[0][0] == four {
		x.four(p, h)
		return
	}
	for _, a := range h.I {
		x.att[a].mac = nil
	}
	round := func(rd int, ent []byte) (*Rep, *Fld) {
		fl := h.flds(rd)
		R := p.Round(rd, fl, [][]byte{ent}, x.H, rd == 6)
		if R != nil {
			h.after(rd, &fl[0], R.ent[0])
		}
		return R, &fl[0]
	}
	round(1, nil)
	var w []uint64
	for _, a := range h.I {
		w = append(w, x.A.bar(x.att[a].yhat)...)
	}
	R, f := round(2, FQ.Pack(w))
	round(3, FQ.Pack(p.openSymbols(f, R, w, x.H)))
	if len(h.I) == 0 {
		return
	}
	var v []uint64
	for _, a := range h.I {
		v = append(v, h.picks[a].v(x.att[a].kept[0], x.att[a].u, x.sh.kP[2816:]))
	}
	round(4, FP.Pack(v))
	v = nil
	for _, a := range h.I {
		var b uint64
		for j := 0; j < 120; j++ {
			if admitted(h.v[a], j) {
				b = addP(b, x.att[a].kept[1+j])
			}
		}
		v = append(v, b)
	}
	round(5, FP.Pack(v))
	if len(h.I) == 0 {
		return
	}
	v = nil
	for _, a := range h.I {
		v = append(v, addVec(FQ, cmul(h.picks[a].c, x.sh.kQ[:1280]), x.att[a].yhat)...)
	}
	round(6, FQ.Pack(v))
}

func (h *Phase) assemble(zs []uint64, a int) []byte {
	k, pk := h.picks[a], pkOf(h.rho, h.t)
	z := addVec(FQ, zs, h.att[a].ypub)
	one := Poly{1}
	o0, o1 := shift(&one, k.k%512), shift(&one, k.k/512)
	copy(z, addVec(FQ, z[:256], o0[:]))
	copy(z[256:], addVec(FQ, z[256:512], o1[:]))
	var t1 []uint64
	for _, v := range h.t {
		u, _ := Power2Round(v)
		t1 = append(t1, u<<13%Q)
	}
	r := subVec(FQ, h.A.apply(z), cmul(k.c, t1))
	var hint [6][256]int
	n := 0
	for i, v := range r {
		if HighBits(v) != k.w1[i/256][i%256] {
			hint[i/256][i%256] = 1
			n++
		}
	}
	var zc [5][256]int64
	for i, v := range z {
		zc[i/256][i%256] = FQ.Centre(v)
		if c := FQ.Centre(v); c >= DSA_G1 || c <= -DSA_G1 {
			return nil
		}
	}
	if n > DSA_OMEGA {
		return nil
	}
	sig := sigEncode(k.ct, zc, hint)
	if !VerifyInternal(pk, h.M, sig) {
		return nil
	}
	gp, err := mldsa.NewPublicKey(mldsa.MLDSA65(), pk)
	if h.M[0] != 255 && (err != nil || mldsa.Verify(gp, h.M[2+h.M[1]:], sig, &mldsa.Options{Context: string(h.M[2 : 2+h.M[1]])}) != nil) {
		note("Go's verifier takes the signature", false, "")
	}
	return sig
}

var msgM = []byte("\x00\x07contextmessage")

func (w *World) online(name string, xs []*BP, y *BC, lie *Lie) {
	w.phase(name, xs, y, lie, sound(y))
}

// sound lists the attempts that are not void
func sound(y *BC) (I []byte) {
	for a, t := range y.att {
		if t.void {
			fmt.Printf("  attempt %d is void\n", a)
		} else {
			I = append(I, byte(a))
		}
	}
	return
}

// phase runs an online phase on the attempts I; kind is the byte of helped Moulin
func (w *World) phase(name string, xs []*BP, y *BC, lie *Lie, I []byte, kind ...[]byte) {
	if y.found != nil {
		return
	}
	w.c++
	n := newNet(w.prefix+name+" online", y.c.net.mach)
	G := y.H
	if kind != nil && kind[0][0] == four {
		G = y.W
	}
	lie.set(n)
	pc := newPicker(y.A)
	var done []chan struct{}
	for _, i := range G {
		x := xs[i]
		approved := msgM
		if r := refusal; r != nil && r.approved != nil && r.run == n.name && r.machine == x.h.mu {
			approved = r.approved
		}
		if y.W == nil || has(y.W, i) {
			x.h.msgs[string(cat(keyHash(y.rho, y.t), approved))] = true
		}
		if r := refusal; r != nil && r.run == n.name && r.machine == x.h.mu {
			r.first = func(req []byte) { x.fresh(req) }
		}
		p := &Party{Run: x.Run, me: x.p.me, k: x.p.k, rid: x.p.rid, th: x.p.th, online: true}
		done = append(done, start(p, n, i, func() { x.sign(p, pc) }, nil))
	}
	Ip := cat(u8(len(I)), I)
	var sigs []string
	guard(n, done, func() {
		c := newCoord(y.Run, n)
		c.online = true
		F, t := catch(func() {
			h := newPhase(y.Batch, y.att, pc, Ip, msgM)
			c.open(enc(append([][]byte{y.c.rid, Ip, h.M}, kind...)...), G)
			var wh, z []uint64
			short := kind != nil && kind[0][0] == four
			if short {
				z = y.four(c, h)
			}
			for rd := 1; rd <= 5 && !short; rd++ {
				fl := h.flds(rd)
				m := c.Recv(rd, fl, y.H, never)
				if rd == 2 {
					wh = h.mustFit(FQ, m.ent[0], &fl[0], y.H, 0, y.f, "w")
				}
				if rd == 3 {
					h.secondRound(FQ, wh, m.ent[0], y.H)
				}
				h.after(rd, &fl[0], m.ent[0])
				c.Send(rd, fl, m, y.H, y.H, nil, nil)
				if rd == 3 || rd == 5 {
					fmt.Printf("  left after round %d: %v\n", rd, h.I)
				}
				if len(h.I) == 0 {
					c.afterLast(y.H)
					return
				}
			}
			if !short {
				fl := h.flds(6)
				z = h.mustFit(FQ, c.Recv(6, fl, y.H, never).ent[0], &fl[0], y.H, 0, y.f, "z")
			}
			for i, a := range h.I {
				if s := h.assemble(z[1280*i:1280*i+1280], a); s != nil {
					if sigs == nil {
						firstSig = s
						same32(name+" first signature", s)
					}
					sigs = append(sigs, hex.EncodeToString(shake256(s, 32)))
				}
			}
		})
		if y.found = F; t != nil {
			fmt.Printf("  %s: a test of the coordinator fails in round %d: %s\n", n.name, c.rd, t.why)
			y.found = &Findings{misfit: t.list}
		}
	})
	if n.report(); noPins {
		return
	}
	eq := fmt.Sprint(sigs) == fmt.Sprint(extra[w.prefix+name+" signature"])
	met[w.prefix+name+" signature"] = true
	if v, has := runsTxt[name+" signatures"]; has {
		delete(runsTxt, name+" signatures")
		note("value "+name+" signatures", v == fmt.Sprint(len(sigs)), "")
	}
	note(w.prefix+name+" signatures", eq, fmt.Sprint(len(sigs)))
	w.findings(n.name, y.found, y.com)
}

// freshTests gives false requests to a party of a batch whose attempts were all spent or void
func (x *BP) freshTests() {
	rid, n, void := x.p.rid, 0, 0
	for a, t := range x.att {
		if t.void {
			void = a
		}
	}
	a, b := byte((void+1)%x.K), byte((void+2)%x.K)
	a, b = min(a, b), max(a, b)
	try := func(req []byte) bool { return refused(func() { x.fresh(req) }) != "" }
	if try(enc(rid, []byte{1, a}, msgM)) {
		n++
	}
	x.att[a].used, x.att[b].used = false, false
	M255 := append([]byte{255}, msgM...)
	x.h.msgs[string(cat(keyHash(x.rho, x.t), M255))] = true
	bad := [][]byte{enc(rid, []byte{1, byte(void)}, msgM), enc(rid, []byte{0}, msgM), enc(rid, []byte{2, b, a}, msgM), enc(rid, []byte{2, a, a}, msgM),
		enc(rid, []byte{1, byte(x.K)}, msgM), enc(rid, []byte{1, a, b}, msgM), enc(x.p.th, []byte{1, a}, msgM), enc(rid, []byte{1, a}, msgM[1:]),
		enc(rid, []byte{1, a}, M255), enc(rid, []byte{1, a}, msgM, nil)}
	for _, r := range bad {
		if try(r) {
			n++
		}
	}
	note("fresh (own test)", n == len(bad)+1 && !try(enc(rid, []byte{2, a, b}, msgM)), fmt.Sprintf("%d of %d false requests refused", n, len(bad)+1))
}
