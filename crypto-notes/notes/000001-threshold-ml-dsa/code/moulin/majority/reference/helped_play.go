package main

import (
	"crypto/sha3"
	"strings"
)

// The worlds of section 8 of moulin-helped-bytes.md.

func sameRun(key string) { same32(key, readN(lastMeter, 32)) }

func (w *World) keygenH(com *Committee) []*Share {
	w.meter = sha3.NewSHAKE256()
	return w.keygen(com)
}

func playHelped(w *World, only string) {
	on := func(s string) bool { return only == "all" || strings.Contains(","+only+",", ","+s+",") }
	if w.name == "key file" {
		playKeyFileH(w)
		return
	} else if w.name == "wide" {
		playWideH(w)
		return
	}
	sh := w.keygenH(w.committeeH(2, 3, 1, 0))
	if sameRun("key generation, 2 of 3"); sh[1] == nil {
		return
	}
	same32("public key", pkOf(sh[1].rho, sh[1].t))
	same32("share of party 1", shake256(sh[1].bytes(), 32))
	nw := w.reshare(sh, []int{1, 3}, w.committeeH(4, 10, 3, 3))
	sameRun("resharing to 4 of 10")
	msgM = []byte("\x00\x00m")
	spend := func(name string, xs []*BP, y *BC) {
		sameRun(name + " batch")
		I := sound(y)
		for n, part := range [][]byte{I[:4], I[4:]} {
			rounds := []string{"four rounds", "six rounds"}[n]
			firstSig = nil
			w.phase(name+" "+rounds, xs, y, nil, part, u8(four+n))
			sameRun(name + ", " + rounds)
			same32(name+", signature on m after "+rounds, firstSig)
		}
	}
	c := w.c
	if on("plain") {
		xs, y := w.batch("plain", sh, []int{1, 2, 3}, 8, 0, 0, nil, 1, 3)
		spend("plain", xs, y)
	}
	if w.c = c + 3; on("packed") && nw[1] != nil {
		xs, y := w.batch("packed", nw, seq(1, 11), 8, 2, 7, nil, 2, 5, 9, 10)
		spend("packed", xs, y)
	}
	if on("own") && nw[1] != nil {
		w.c = c + 6
		w.ownTests(sh, nw)
	}
}

func playKeyFileH(w *World) {
	form := ownForm(w)
	sh := w.keygenH(w.committeeH(2, 3, 1, 0))
	next := w.committeeH(2, 3, 1, 3)
	nw := w.reshare(sh, []int{1, 3}, next)
	report := reportOf(nw[1], sh[1].name)
	msgM = fileMessage(report)
	for _, r := range []struct {
		kind        int
		phase, file string
	}{{six, "six rounds", "key file"}, {four, "four rounds", "key file after four rounds"}} {
		xs, y := w.batch("file", nw, []int{1, 2, 3}, 8, 0, 0, nil, 1, 3)
		firstSig = nil
		w.phase("file", xs, y, nil, sound(y), u8(r.kind))
		sameRun(form + r.phase)
		file := enc(next.b, report, firstSig)
		same32(form+r.file, shake256(file, 32))
		note("the key file is valid", validFile(file), "")
	}
}

func playWideH(w *World) {
	form := ownForm(w)
	sh := w.keygenH(w.committeeH(3, 6, 1, 0))
	sameRun(form + "key generation, 3 of 6")
	nw := w.reshare(sh, []int{1, 2, 3, 5}, w.committeeH(4, 5, 1, 6))
	sameRun(form + "resharing to 4 of 5")
	msgM = []byte("\x00\x00m")
	for _, r := range []struct {
		name         string
		on           []*Share
		set, signers []int
		k, holders   int
	}{{"plain", sh, []int{1, 2, 4, 5, 6}, []int{2, 5, 6}, 0, 0}, {"packed", sh, seq(1, 7), []int{3, 5, 6}, 2, 4},
		{"no helper", nw, []int{1, 2, 3, 5}, []int{1, 2, 3, 5}, 0, 0}} {
		xs, y := w.batch(r.name, r.on, r.set, 4, r.k, r.holders, nil, r.signers...)
		sameRun(form + r.name + " batch")
		I := sound(y)
		for n, part := range [][]byte{I[:2], I[2:]} {
			rounds := []string{"four rounds", "six rounds"}[n]
			firstSig = nil
			w.phase(r.name+" "+rounds, xs, y, nil, part, u8(four+n))
			sameRun(form + r.name + ", " + rounds)
			same32(form+r.name+", signature after "+rounds, shake256(firstSig, 32))
		}
	}
}

// ownForm keeps the lines of the form that this run plays, in a file that holds both.
func ownForm(w *World) string {
	form := map[bool]string{false: "unsealed, ", true: "sealed, "}[w.sealed]
	for k := range runsTxt {
		if !strings.HasPrefix(k, form) {
			delete(runsTxt, k)
		}
	}
	return form
}
