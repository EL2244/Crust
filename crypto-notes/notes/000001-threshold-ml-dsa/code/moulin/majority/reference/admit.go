package main

import (
	"bytes"
	"crypto/mlkem"
	"encoding/binary"
	"fmt"
)

// Host is what one machine holds between runs.
type Host struct {
	mu     int
	dk     *mlkem.DecapsulationKey1024
	hedge  []byte
	sealed bool              // the form that it is set to run
	suite  string            // and the first string of its tasks
	old    []byte            // helped Moulin: the name of the old sharing, kept with the share
	disk   map[string][]byte // stored shares by the hash of the description
	appr   []*Approval
	msgs   map[string]bool // approved messages, by key hash and M'
	own    []byte          // the message of the key file, formed from the stored share
}

// Approval of one key generation, or of one role in one resharing.
type Approval struct {
	kind  int
	isNew bool
	desc  []byte // the description (the new one in a resharing)
	name  []byte
	old   []byte // a new party: the old description and the key of the old key file
	rho   []byte
	t     []uint64
}

func (w *World) host(mu int) *Host {
	if w.hosts == nil {
		w.hosts = map[int]*Host{}
	}
	if w.hosts[mu] == nil {
		w.hosts[mu] = &Host{mu: mu, dk: w.kem(mu), hedge: w.seed("hedge", mu, 0), sealed: w.sealed, suite: w.suite(), disk: map[string][]byte{}, msgs: map[string]bool{}}
	}
	return w.hosts[mu]
}
func (h *Host) ek() []byte { return h.dk.EncapsulationKey().Bytes() }
func (h *Host) store(s *Share) {
	if h.disk[string(s.com.h)] != nil {
		fail("the disk holds a share for this description")
	}
	h.disk[string(s.com.h)] = s.bytes()
}

// denc reads enc strictly: shortest lengths, whole bytes, nothing left over.
func denc(b []byte) [][]byte {
	var out [][]byte
	for len(b) > 0 {
		n := int(b[0])
		if n < 1 || n > 8 || len(b) < 1+n || (n > 1 && b[1] == 0) {
			fail("Form: no enc")
		}
		var v uint64
		for _, x := range b[1 : 1+n] {
			v = v<<8 | uint64(x)
		}
		if v%8 != 0 || v/8 > uint64(len(b)-1-n) {
			fail("Form: no enc")
		}
		out, b = append(out, b[1+n:1+n+int(v/8)]), b[1+n+int(v/8):]
	}
	return out
}

func readCommittee(b []byte) *Committee {
	if len(b) >= 4 && b[2] == 72 {
		return distinctKeys(readHelped(b))
	}
	if len(b) < 3 || b[2] != 97 {
		fail("Admit: form of the description")
	}
	T, N := int(b[0]), int(b[1])
	if T < 3 || T > N || N > 128 || len(b) != 3+1568*N+96 {
		fail("Admit: sizes of the description")
	}
	return distinctKeys(&Committee{T, N, int(b[len(b)-1]), b, Hash("cohort", b), 0})
}
func distinctKeys(c *Committee) *Committee {
	seen := map[string]bool{}
	for i := 1; i <= c.N; i++ {
		if seen[string(c.ek(i))] {
			fail("Admit: a key stands twice")
		}
		seen[string(c.ek(i))] = true
	}
	return c
}
func (c *Committee) placeOf(ek []byte) int {
	for i := 1; i <= c.N; i++ {
		if bytes.Equal(c.ek(i), ek) {
			return i
		}
	}
	return 0
}

// order stands in the 96 bytes of the application (the caller's choice)
func (c *Committee) order() []byte { return c.b[len(c.b)-96:] }

func readShare(b []byte) *Share {
	if len(b) < 64 || !bytes.Equal(b[len(b)-64:], Hash("record", b[:len(b)-64])) {
		fail("Admit: hash of the stored share")
	}
	p := denc(b[:len(b)-64])
	if len(p) != 8 {
		fail("Admit: form of the stored share")
	}
	s := &Share{name: p[0], com: readCommittee(p[1]), rho: p[3]}
	var a, c, d bool
	s.t, a = FQ.Unpack(p[4], 1536)
	n := keyLen
	if s.com.helped() {
		n = storedLen
	}
	s.kP, c = FP.Unpack(p[5], n[0])
	s.kQ, d = FQ.Unpack(p[6], n[1])
	if !a || !c || !d || len(p[2]) != 1 || len(p[3]) != 32 || len(p[7]) != 64*s.com.N || p[2][0] < 1 || int(p[2][0]) > s.com.N {
		fail("Admit: form of the stored share")
	}
	s.i, s.keys = int(p[2][0]), make([][]byte, s.com.N+1)
	for j := 1; j <= s.com.N; j++ {
		s.keys[j] = p[7][64*(j-1) : 64*j]
	}
	return s
}

// Adm is what Admit leaves: all of it comes from the host, but the kind, K, S, kappa and w.
type Adm struct {
	kind, K, kappa, w int
	com, nc           *Committee
	S, W              []int  // W: the signers of helped Moulin
	me                int    // index
	sh                *Share // stored share; only its public part at a new party
}

func (h *Host) find(ok func(*Approval) bool) int {
	for n, a := range h.appr {
		if ok(a) {
			return n
		}
	}
	fail("Admit: no approval")
	return -1
}
func (h *Host) load(ch, name, kh []byte, needKey bool) *Share {
	b := h.disk[string(ch)]
	if b == nil {
		fail("Admit: no share for this description")
	}
	s := readShare(b)
	if !bytes.Equal(s.com.h, ch) || !bytes.Equal(s.name, name) {
		fail("Admit: name of the sharing")
	}
	if !bytes.Equal(keyHash(s.rho, s.t), kh) {
		fail("Admit: key hash")
	}
	if p := s.com.placeOf(h.ek()); p != s.i && (needKey || p != 0) {
		fail("Admit: own key at another index")
	}
	return s
}

func (h *Host) admit(task []byte, isNew bool) *Adm {
	p := denc(task)
	if len(p) < 6 || string(p[0]) != h.suite || len(p[1]) != 1 || len(p[2]) != 1 || len(p[4]) < 1 {
		fail("Admit: form of the task")
	}
	a := &Adm{kind: int(p[1][0]), K: int(p[2][0])}
	var signers []byte
	if h.suite == suiteH && (a.kind == 2 || a.kind == 4) && len(p) > 6 {
		signers, p = p[6], append(p[:6:6], p[7:]...)
	}
	n, known := map[int]int{1: 6, 2: 7, 3: 8, 4: 8}[a.kind]
	if h.sealed {
		if string(p[len(p)-1]) != "sealed" {
			fail("Admit: not the form that is set")
		}
		n++
	}
	if !known || len(p) != n {
		fail("Admit: kind or count of parts")
	}
	m, wide := int(p[4][0]), 1
	if a.kind == 3 {
		wide = 2
	}
	if len(p[4]) != 1+wide*m {
		fail("Admit: form of the set")
	}
	for j := 0; j < m; j++ {
		i := int(p[4][1+wide*j])
		if wide == 2 {
			i = int(binary.LittleEndian.Uint16(p[4][1+2*j:]))
		}
		a.S = append(a.S, i)
	}
	batch, spend := a.kind == 2 || a.kind == 4, -1
	if (batch && (a.K < 4 || a.K > 32 || a.K%4 != 0)) || (!batch && a.K != 0) {
		fail("Admit: K")
	}
	if isNew && a.kind != 3 {
		fail("Admit: role")
	}
	switch a.kind {
	case 1:
		spend = h.find(func(x *Approval) bool { return x.kind == 1 && bytes.Equal(Hash("cohort", x.desc), p[3]) })
		a.com = readCommittee(h.appr[spend].desc)
		a.me = a.com.placeOf(h.ek())
		if len(p[5]) != 0 || m != a.com.N || h.disk[string(a.com.h)] != nil {
			fail("Admit: test 2")
		}
	case 2, 4:
		a.sh = h.load(p[3], p[5], p[map[int]int{2: 6, 4: 7}[a.kind]], false)
		a.com, a.me = a.sh.com, a.sh.i
	case 3:
		spend = h.find(func(x *Approval) bool {
			return x.kind == 3 && x.isNew == isNew && bytes.Equal(x.name, p[5]) && bytes.Equal(Hash("cohort", x.desc), p[6])
		})
		x := h.appr[spend]
		a.nc = readCommittee(x.desc)
		if isNew {
			a.com, a.me = readCommittee(x.old), a.nc.placeOf(h.ek())
			a.sh = &Share{name: x.name, com: a.com, rho: x.rho, t: x.t}
			if a.me == 0 || !bytes.Equal(a.com.h, p[3]) || !bytes.Equal(keyHash(x.rho, x.t), p[7]) || h.disk[string(a.nc.h)] != nil {
				fail("Admit: test 4, new party")
			}
		} else {
			a.sh = h.load(p[3], p[5], p[7], true)
			a.com, a.me = a.sh.com, a.sh.i
		}
		if bytes.Compare(a.nc.order(), a.com.order()) <= 0 {
			fail("Admit: order number")
		}
	}
	for j, i := range a.S {
		if i < 1 || i > a.com.N || (j > 0 && i <= a.S[j-1]) {
			fail("Admit: S does not rise within 1..N")
		}
	}
	if string(a.com.suite()) != h.suite || (a.nc != nil && string(a.nc.suite()) != h.suite) {
		fail("Admit: a description of another form")
	}
	least := a.com.T
	if batch && a.com.helped() {
		least, a.W = a.com.n0(), readSigners(signers, a.com, a.S)
	}
	if m < least || (!isNew && !has(a.S, a.me)) {
		fail("Admit: S too small, or without the party")
	}
	if a.kind == 4 {
		if len(p[6]) != 2 {
			fail("Admit: form of kappa, w")
		}
		a.kappa, a.w = int(p[6][0]), int(p[6][1])
		if a.kappa < 2 || 2*(a.com.f()+a.kappa-1)+1 > m || a.w < least || a.w > m {
			fail("Admit: kappa or w")
		}
	}
	if spend >= 0 {
		h.appr = append(h.appr[:spend:spend], h.appr[spend+1:]...)
	}
	return a
}
func placeIn(S []int, i int) int {
	for p, x := range S {
		if x == i {
			return p
		}
	}
	panic("place")
}

func refused(f func()) (why string) {
	defer func() {
		if e := recover(); e != nil {
			why = e.(failure).why
		}
	}()
	f()
	return ""
}

// admitTests gives false tasks to machine 1 (index 2) of the world extra.
func (w *World) admitTests(sh []*Share) {
	h, com := w.host(1), sh[2].com
	good := func(kappa int) [][]byte {
		if kappa > 0 {
			return append([][]byte{}, newBatch(sh[2], []int{1, 2, 4, 5, 6, 7, 8}, 8, kappa, 4, w.sealed).parts...)
		}
		return append([][]byte{}, newBatch(sh[2], []int{2, 3, 5, 8}, 4, 0, 0, w.sealed).parts...)
	}
	with := func(kappa, at int, v []byte) []byte { p := good(kappa); p[at] = v; return enc(p...) }
	turn := func(b []byte) []byte { b = append([]byte{}, b...); b[0] ^= 1; return b }
	other := enc(append(good(0), []byte("sealed"))...)
	if w.sealed {
		other = enc(good(0)[:7]...)
	}
	kg := newKG(com, w.sealed).task()
	nc := w.committee(3, 3, 8)
	rs := func(c *Committee) []byte { return newRS(sh[2], []int{1, 2, 3}, c, w.sealed).task() }
	type tc struct {
		what string
		run  func()
	}
	adm := func(t []byte) func() { return func() { h.admit(t, false) } }
	bad := []tc{
		{"suite", adm(with(0, 0, []byte("moulin-m-2")))}, {"kind 5", adm(with(0, 1, u8(5)))}, {"kind 4 on a plain task", adm(with(0, 1, u8(4)))},
		{"K 0", adm(with(0, 2, u8(0)))}, {"K 6", adm(with(0, 2, u8(6)))}, {"K 36", adm(with(0, 2, u8(36)))},
		{"committee", adm(with(0, 3, turn(com.h)))}, {"S falls", adm(with(0, 4, []byte{4, 3, 2, 5, 8}))}, {"S repeats", adm(with(0, 4, []byte{4, 2, 2, 5, 8}))},
		{"S holds 0", adm(with(0, 4, []byte{4, 0, 2, 5, 8}))}, {"S holds 9", adm(with(0, 4, []byte{4, 2, 3, 5, 9}))}, {"S below T", adm(with(0, 4, []byte{2, 2, 3}))},
		{"S without the party", adm(with(0, 4, []byte{3, 3, 5, 8}))}, {"count of S", adm(with(0, 4, []byte{3, 2, 3, 5, 8}))},
		{"name", adm(with(0, 5, turn(sh[2].name)))}, {"key hash", adm(with(0, 6, turn(good(0)[6])))}, {"other form", adm(other)},
		{"one more part", adm(enc(append(good(0), nil)...))}, {"bytes left over", adm(append(enc(good(0)...), 1))},
		{"long length", adm(append([]byte{2, 0}, enc(good(0)...)[1:]...))},
		{"kappa 1", adm(with(3, 6, []byte{1, 4}))}, {"kappa 4", adm(with(3, 6, []byte{4, 4}))}, {"w 2", adm(with(3, 6, []byte{3, 2}))}, {"w 8", adm(with(3, 6, []byte{3, 8}))},
		{"key generation, no approval", adm(kg)},
		{"key generation, share on disk", func() {
			h.appr = []*Approval{{kind: 1, desc: com.b}}
			h.admit(kg, false)
		}},
		{"resharing, no approval", adm(rs(nc))},
		{"resharing, approval spent", func() {
			h.appr = []*Approval{{kind: 3, desc: nc.b, name: sh[2].name}}
			if refused(adm(rs(nc))) == "" {
				h.admit(rs(nc), false)
			}
		}},
		{"resharing, same order", func() {
			c := w.committee(3, 3, 0)
			h.appr = []*Approval{{kind: 3, desc: c.b, name: sh[2].name}}
			h.admit(rs(c), false)
		}},
		{"share changed on disk", func() {
			keep := h.disk[string(com.h)]
			defer func() { h.disk[string(com.h)] = keep }()
			h.disk[string(com.h)] = turn(keep)
			h.admit(enc(good(0)...), false)
		}},
		{"share of another party", func() {
			keep := h.disk[string(com.h)]
			defer func() { h.disk[string(com.h)] = keep }()
			h.disk[string(com.h)] = sh[3].bytes()
			h.admit(enc(good(0)...), false)
		}},
	}
	n := 0
	for _, t := range bad {
		h.appr = nil
		if why := refused(t.run); why != "" {
			n++
			if verbose {
				fmt.Printf("  refused %-32s %s\n", t.what, why)
			}
		} else {
			fmt.Println("  ADMITTED a false task:", t.what)
		}
	}
	h.appr = nil
	ok := n == len(bad) && refused(adm(enc(good(0)...))) == "" && refused(adm(enc(good(3)...))) == ""
	note("admit (own test)", ok, fmt.Sprintf("%d of %d false tasks refused", n, len(bad)))
}
