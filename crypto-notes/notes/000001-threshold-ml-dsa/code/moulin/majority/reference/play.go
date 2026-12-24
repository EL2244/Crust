package main

import "strings"

func middle(n int) int { return n / 2 }
func first(int) int    { return 0 }
func final(n int) int  { return n - 1 }

func play(w *World, only string) {
	T, N, plain, hw, old, T2, N2 := 3, 5, []int{1, 3, 4}, 3, []int{2, 4, 5}, 3, 3
	if w.name == "wide" {
		w.prefix = "wide "
		T, N, plain, hw, old, T2, N2 = 5, 7, []int{1, 2, 4, 5, 6, 7}, 6, []int{1, 3, 4, 5, 6, 7}, 7, 8
	}
	on := func(s string) bool { return only == "all" || strings.Contains(","+only+",", ","+s+",") }
	if w.name == "extra" {
		playExtra(w, on)
		return
	}
	if w.name == "even" {
		playEven(w, on)
		return
	}
	if w.name == "key file" {
		playKeyFile(w)
		return
	}
	com := w.committee(T, N, 0)
	same32("committee hash", com.h)
	sh := w.keygen(com)
	if sh[1] == nil {
		return
	}
	same32("public key", pkOf(sh[1].rho, sh[1].t))
	same32("name", sh[1].name)
	same32("share 1", shake256(sh[1].bytes(), 32))
	if on("plain") {
		w.c = 1
		xs, y := w.batch("plain", sh, plain, 4, 0, 0, nil)
		w.online("plain", xs, y, nil)
	}
	if on("packed") {
		w.c = 3
		xs, y := w.batch("packed", sh, seq(1, N+1), 4, 2, hw, nil)
		w.online("packed", xs, y, nil)
	}
	if on("reshare") {
		w.c = 5
		w.reshare(sh, old, w.committee(T2, N2, N))
	}
	if w.name == "wide" {
		return
	}
	if w.sealed {
		const per = 0x0807060504030201
		same32("plain draw in a later period", cat(sealedDraw(w.host(0).hedge, 2, 0, per, w.seed("prepare", 0, 2), com.ek(1))))
		same32("reshare draw in a later period", cat(sealedDraw(w.host(5).hedge, 3, 1, per, w.seed("reshare", 5, 12), w.host(5).ek())))
	}
	if on("failplain") {
		w.c = 6
		w.batch("failed plain", sh, plain, 4, 0, 0, &Lie{5, middle})
	}
	if on("failpacked") {
		w.c = 7
		w.batch("failed packed", sh, seq(1, N+1), 4, 2, hw, &Lie{5, middle})
	}
	if on("nopick") && !w.sealed {
		w.c, noPins = 1, true
		xs, y := w.batch("again", sh, plain, 4, 0, 0, nil)
		noPins, msgM = false, cat([]byte("\x00\x07context"), u64(22014705))
		w.online("no pick", xs, y, nil)
	}
}

func playEven(w *World, on func(string) bool) {
	w.prefix = "even "
	sh := w.keygen(w.committee(6, 7, 0))
	if sh[1] == nil {
		return
	}
	if on("plain") {
		xs, y := w.batch("plain", sh, []int{1, 2, 3, 5, 6, 7}, 4, 0, 0, nil)
		w.online("plain", xs, y, nil)
	}
	w.c = 3
	moved := w.reshare(sh, []int{1, 2, 4, 5, 6, 7}, w.committee(4, 5, 7))
	if moved[1] != nil && on("moved") {
		xs, y := w.batch("moved", moved, []int{1, 2, 4, 5}, 4, 0, 0, nil)
		w.online("moved", xs, y, nil)
	}
}

func playExtra(w *World, on func(string) bool) {
	w.prefix = "extra "
	c0, c1, S := uint64(37), uint64(43), []int{2, 3, 5, 8}
	if w.sealed {
		c0, c1 = 22, 24
	}
	w.c = c0 - 1
	sh := w.keygen(w.committee(3, 8, 0))
	if sh[1] == nil {
		return
	}
	if on("admit") {
		w.admitTests(sh)
	}
	if on("plain") {
		w.c = c1 - 1
		xs, y := w.batch("plain", sh, S, 8, 0, 0, nil)
		w.online("plain", xs, y, nil)
		if xs[0].ready {
			xs[0].freshTests()
		}
	}
	if on("packed") {
		w.c = c1 + 1
		xs, y := w.batch("packed", sh, []int{1, 2, 4, 5, 6, 7, 8}, 8, 3, 4, nil)
		w.online("packed", xs, y, nil)
	}
	if on("lastbyte") {
		w.c = c1 + 3
		w.batch("last byte", sh, S, 4, 0, 0, &Lie{17, final})
	}
	if on("firstbyte") {
		w.c = c1 + 4
		w.batch("first byte", sh, S, 4, 0, 0, &Lie{3, first})
	}
	if on("last") {
		w.c = c1 + 5
		xs, y := w.batch("last", sh, S, 4, 0, 0, nil)
		w.online("last", xs, y, &Lie{4, first})
	}
}
