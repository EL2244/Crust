package main

import (
	"fmt"
	"slices"
	"strings"
)

// Own tests of helped Moulin: false inputs that no vector holds meet Admit, Fresh, Verdict, Tags and Fit.

var lax = false // the coordinator of a resharing passes on lists that fail its own tests

func allRefused(what string, bad map[string]func(), good ...func()) {
	n, ok := 0, true
	for name, f := range bad {
		if why := refused(f); why != "" {
			n++
			if verbose {
				fmt.Printf("  refused %-32s %s\n", name, why)
			}
		} else {
			fmt.Println("  TAKEN, though false:", name)
		}
	}
	for _, f := range good {
		ok = ok && refused(f) == ""
	}
	note(what+" (own test)", ok && n == len(bad), fmt.Sprintf("%d of %d refused", n, len(bad)))
}

// admitH gives tasks to index 2 of the sharing at 4 of 10 with f = 3
func (w *World) admitH(nw []*Share) {
	s := nw[2]
	h := w.host(s.com.mu0 + 1)
	parts := func(S []int, kappa, hw int, W ...int) [][]byte {
		return slices.Clone(newBatch(s, S, 4, kappa, hw, w.sealed, W...).parts)
	}
	adm := func(p [][]byte) func() { return func() { h.admit(enc(p...), false) } }
	plain := func(at int, v ...byte) func() {
		p := parts(seq(1, 9), 0, 0, 2, 5, 6, 8)
		p[at] = v
		return adm(p)
	}
	packed := func(kappa, hw byte) func() {
		p := parts(seq(1, 11), 2, 7, 2, 5, 9, 10)
		p[7] = []byte{kappa, hw}
		return adm(p)
	}
	desc := func(T, N, f int) func() { return func() { readCommittee(w.committeeH(T, N, f, 20).b) } }
	move := func(nc *Committee, S ...int) func() {
		return func() {
			h.appr = []*Approval{{kind: 3, desc: nc.b, name: s.name}}
			h.admit(newRS(s, S, nc, w.sealed).task(), false)
		}
	}
	allRefused("admit", map[string]func(){
		"suite of majority Moulin": plain(0, []byte("moulin-m-1")...),
		"S below 2f + 1":           plain(4, 6, 1, 2, 3, 5, 6, 8),
		"T - 1 signers":            plain(6, 3, 2, 5, 6),
		"T + 1 signers":            plain(6, 5, 2, 5, 6, 7, 8),
		"count of W":               plain(6, 3, 2, 5, 6, 8),
		"W falls":                  plain(6, 4, 5, 2, 6, 8),
		"W repeats":                plain(6, 4, 2, 2, 6, 8),
		"W outside S":              plain(6, 4, 2, 5, 6, 9),
		"no W":                     adm(slices.Delete(parts(seq(1, 9), 0, 0, 2, 5, 6, 8), 6, 7)),
		"w below 2f + 1":           packed(2, 6),
		"w above m":                packed(2, 11),
		"kappa 3":                  packed(3, 7),
		"T = 1":                    desc(1, 3, 1),
		"f = 0":                    desc(2, 3, 0),
		"f = T":                    desc(2, 5, 2),
		"2f + 1 above N":           desc(3, 4, 2),
		"T above N":                desc(4, 3, 1),
		"resharing from T - 1":     move(w.committeeH(2, 3, 1, 20), 1, 2, 3),
		"resharing to majority":    move(w.committee(3, 3, 20), 1, 2, 3, 4),
	}, plain(6, 4, 1, 5, 6, 8), packed(2, 10), desc(2, 3, 1), move(w.committeeH(2, 3, 1, 20), 1, 2, 3, 4))
	h.appr = nil
}

// falseMove runs a resharing to new machines and tells whether all new parties stop on this test and store nothing
func (w *World) falseMove(sh []*Share, mu0 int, test string) bool {
	stopped.Clear()
	lax = true
	out := w.reshare(sh, []int{1, 3}, w.committeeH(2, 3, 1, mu0))
	lax = false
	for i := 1; i <= 3; i++ {
		why, _ := stopped.Load(1 + i)
		if out[i] != nil || len(w.host(mu0+i-1).disk) != 0 || !strings.HasPrefix(fmt.Sprint(why), test) {
			return false
		}
	}
	return true
}

// otherSizes signs on paths that no vector takes: holders that do not deal, T above 2f + 1, more outputs a dealing, no helper,
// and parties of a packed batch that are no holders between those that are
func (w *World) otherSizes() {
	signs := func(what string, sh []*Share, S []int, kappa, hw int, W ...int) {
		xs, y := w.batch("own", sh, S, 8, kappa, hw, nil, W...)
		I, ok := sound(y), true
		for n, part := range [][]byte{I[:4], I[4:]} {
			firstSig = nil
			w.phase("own", xs, y, nil, part, u8(four+n))
			ok = ok && firstSig != nil
		}
		note("other sizes (own test)", ok, what)
	}
	a := w.keygenH(w.committeeH(4, 6, 1, 80))
	signs("4 of 6, f = 1, plain", a, []int{1, 2, 3, 5, 6}, 0, 0, 2, 3, 5, 6)
	signs("4 of 6, f = 1, packed", a, seq(1, 7), 2, 5, 2, 4, 5, 6)
	b := w.reshare(a, []int{1, 2, 4, 5, 6}, w.committeeH(3, 3, 1, 90))
	signs("3 of 3, f = 1, no helper", b, []int{1, 2, 3}, 0, 0, 1, 2, 3)
}

func (w *World) ownTests(sh, nw []*Share) {
	defer w.otherSizes()
	w.admitH(nw)
	for n, at := range [][2]int{{0, 0}, {0, 2943}, {0, 2952}, {0, 5911}, {1, 0}, {1, 2607}} {
		h, s := w.host(0), *sh[1]
		s.kP, s.kQ = slices.Clone(s.kP), slices.Clone(s.kQ)
		k := [2][]uint64{s.kP, s.kQ}[at[0]]
		k[at[1]] = fields[at[0]].Add(k[at[1]], 1)
		h.disk[string(s.com.h)] = s.bytes()
		note("tags (own test)", w.falseMove(sh, 30+3*n, "Tags"), fmt.Sprint("a shifted old share, ", at))
		h.disk[string(s.com.h)] = sh[1].bytes()
	}
	for n, at := range []func(int) int{first, middle, func(n int) int { return n - 2 }} {
		w.lie = &Lie{2, at}
		note("fit (own test)", w.falseMove(sh, 60+3*n, "Fit"), "a false point in the deal")
		w.lie = nil
	}
	xs, y := w.batch("own", sh, []int{1, 2, 3}, 12, 0, 0, nil, 1, 3)
	I := sound(y)
	lied := func(I []byte, rd, m, step int) (zeros bool) {
		firstSig, falseSum = nil, func(r int, add [][]uint64) {
			for k := 0; r == rd && k < len(add[m]); k += step {
				add[m][k] = fields[m].Add(add[m][k], 1)
			}
		}
		w.phase("own", xs, y, nil, I, u8(four))
		falseSum = nil
		return slices.Max(lastFour.ent[0][0]) == 0 && slices.Max(lastFour.ent[0][2]) == 0
	}
	note("verdict (own test)", lied(I[:2], 1, 1, 2*1536) && firstSig == nil, "a false sum of w on one attempt: zeros from both signers")
	note("cover (own test)", !lied(I[2:6], 2, 0, 1) && firstSig == nil, "a false v: no signature")
	a, b, rid := I[6], I[7], y.c.rid
	at := func(p int, parts ...[]byte) func() { return func() { xs[p].fresh(enc(parts...)) } }
	foreign := fileMessage(reportOf(nw[1], sh[1].name))
	xs[0].h.msgs[string(cat(keyHash(y.rho, y.t), foreign))] = true
	allRefused("fresh", map[string]func(){
		"no kind":                  at(0, rid, []byte{1, a}, msgM),
		"kind 0":                   at(0, rid, []byte{1, a}, msgM, u8(0)),
		"kind 3":                   at(0, rid, []byte{1, a}, msgM, u8(3)),
		"kind of two bytes":        at(0, rid, []byte{1, a}, msgM, u16(1)),
		"four rounds at a helper":  at(1, rid, []byte{1, a}, msgM, u8(four)),
		"not approved, four":       at(0, rid, []byte{1, a}, msgM[1:], u8(four)),
		"not approved, six":        at(0, rid, []byte{1, a}, msgM[1:], u8(six)),
		"spent on four, now six":   at(0, rid, []byte{1, I[0]}, msgM, u8(six)),
		"twice":                    at(0, rid, []byte{2, a, a}, msgM, u8(four)),
		"falls":                    at(0, rid, []byte{2, b, a}, msgM, u8(four)),
		"empty":                    at(0, rid, []byte{0}, msgM, u8(four)),
		"foreign key file, signer": at(0, rid, []byte{1, a}, foreign, u8(four)),
		"foreign key file, helper": at(1, rid, []byte{1, a}, foreign, u8(six)),
	}, at(1, rid, []byte{1, a}, msgM[1:], u8(six)), at(0, rid, []byte{1, a}, msgM, u8(four)))
	lied(I[7:], 0, 0, 1)
	note("rest of the batch (own test)", firstSig != nil, "it signs after a failed Verdict")
}
