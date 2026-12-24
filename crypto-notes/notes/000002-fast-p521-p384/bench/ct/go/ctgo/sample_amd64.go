package main

import (
	"unsafe"

	"fastp"
)

const userAccess = 0

//go:noescape
func reloadPlain(w *[12]uint64) uint64

//go:noescape
func reloadIndexed(w *[12]uint64) uint64

func reloadControls() []fastp.CTOp {
	op := func(name string, f func(out, k []byte) int) fastp.CTOp {
		return fastp.CTOp{Curve: "P-384", Name: name, Inputs: "D", Run: f}
	}
	twice := func(w *[12]uint64, k []byte) {
		b := (*[96]byte)(unsafe.Pointer(w))
		copy(b[copy(b[:], k[:48]):], k[:48])
	}
	return []fastp.CTOp{
		op("reload_plain", func(out, k []byte) int { var w [12]uint64; twice(&w, k); return finish(out, reloadPlain(&w), k) }),
		op("reload_indexed", func(out, k []byte) int { var w [12]uint64; twice(&w, k); return finish(out, reloadIndexed(&w), k) }),
	}
}
