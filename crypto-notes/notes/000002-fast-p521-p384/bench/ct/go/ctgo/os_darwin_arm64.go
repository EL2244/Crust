package main

import "strconv"

// As in sample.c: macOS does not pin threads, and its counter ticks at 24 MHz. The kind of core is told by the nops that it runs in a cycle.

const coarse = true

func openCounter()     {}
func pin(...int)       {}
func bypass(bool) bool { return false }
func bypassOff() bool  { return false }
func nops(n uint64)
func integers(unit uint64)

func width() float64 {
	t0 := ticks()
	chain()
	chain()
	chain()
	t1 := ticks()
	nops(300)
	return 48000 / float64(ticks()-t1) * float64(t1-t0) / 9000
}

func right(kind string) bool {
	if kind == "" {
		return true
	}
	w := width()
	top, _ := strconv.ParseFloat(kind[1:], 64)
	if kind[0] == 'W' {
		return w > 0.9*top && w < 1.5*top
	}
	return w < 0.8*top && w > 0.35*top
}

const far = 16384 // the stride of lookup_large: pages and the first-level cache are larger
