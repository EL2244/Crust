package main

import "bytes"

var firstSig []byte

// report and key file by section 2 of the appendix on bytes
func reportOf(s *Share, old []byte) []byte {
	return enc(s.com.h, s.name, s.rho, FQ.Pack(s.t), s.com.suite(), old)
}
func fileMessage(report []byte) []byte { return cat([]byte{255}, Hash("holds", report)) }

func validFile(file []byte) bool {
	p := denc(file)
	if len(p) != 3 {
		return false
	}
	r := denc(p[1])
	if len(r) != 6 || !bytes.Equal(r[0], Hash("cohort", p[0])) {
		return false
	}
	t, _ := FQ.Unpack(r[3], 1536)
	return VerifyInternal(pkOf(r[2], t), fileMessage(p[1]), p[2])
}

// A key at 3 of 3 moves to another committee of 3 of 3, which signs its key file on a batch of 8.
func playKeyFile(w *World) {
	sh := w.keygen(w.committee(3, 3, 0))
	next := w.committee(3, 3, 3)
	nw := w.reshare(sh, []int{1, 2, 3}, next)
	xs, y := w.batch("file", nw, []int{1, 2, 3}, 8, 0, 0, nil)
	for i := 1; i <= 3; i++ {
		w.host(2 + i).own = fileMessage(reportOf(nw[i], sh[1].name))
	}
	report := reportOf(nw[1], sh[1].name)
	msgM = fileMessage(report)
	w.online("file", xs, y, nil)
	file := enc(next.b, report, firstSig)
	same32("report", shake256(report, 32))
	same32("message", msgM)
	same32("key file", shake256(file, 32))
	note("the key file is valid", validFile(file), "")
	note("another old name is refused", !validFile(enc(next.b, reportOf(nw[1], nil), firstSig)), "")
}
