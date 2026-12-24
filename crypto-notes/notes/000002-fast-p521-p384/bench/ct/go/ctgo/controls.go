package main

import (
	"encoding/binary"

	"fastp"
)

// controls.c in Go: functions whose behaviour is known.

//go:noinline
func mix(k []byte, rounds int) uint64 {
	le := binary.LittleEndian
	a, b, c := 1^le.Uint64(k)^le.Uint64(k[24:]), 2^le.Uint64(k[8:])^le.Uint64(k[32:]), 3^le.Uint64(k[16:])^le.Uint64(k[40:])
	for range 25 * rounds {
		a = a*b + c
		b += a
		c ^= a
	}
	return a
}

func finish(out []byte, a uint64, k []byte) int {
	copy(out, k[:48])
	binary.LittleEndian.PutUint64(out[48:], a)
	return 0
}

//go:noinline
func times(a uint64, n int) uint64 {
	for range n {
		a *= 0x2545f491
	}
	return a
}

var table [256 * far]byte

func lookup(out, k []byte, step int) int {
	var a uint64
	for j := 0; j < 2048; j += 64 {
		a += uint64(table[j])
	}
	a += mix(k, 20)
	fence()
	a += uint64(table[int(k[47])*step])
	fence()
	return finish(out, a^mix(k, 20), k)
}

// early is the control of the calibration (controls.py).
var early = fastp.CTOp{Curve: "P-384", Name: "early", Inputs: "D", Run: func(out, k []byte) int {
	if k[22] == 0 {
		return finish(out, mix(k, 20), k)
	}
	return finish(out, mix(k, 40), k)
}}

func controls() []fastp.CTOp {
	for i := range table {
		table[i] = 1
	}
	op := func(name string, f func(out, k []byte) int) fastp.CTOp {
		return fastp.CTOp{Curve: "P-384", Name: name, Inputs: "D", Run: f}
	}
	return append([]fastp.CTOp{
		op("clean", func(out, k []byte) int { return finish(out, mix(k, 40), k) }),
		op("branch", func(out, k []byte) int {
			a := mix(k, 20)
			if k[47]&1 == 1 {
				a = times(a, 1)
			}
			return finish(out, a^mix(k, 20), k)
		}),
		op("branch_rare", func(out, k []byte) int {
			a := mix(k, 20)
			if k[22]&31 == 22 {
				a = times(a, 100)
			}
			return finish(out, a^mix(k, 20), k)
		}),
		op("lookup_large", func(out, k []byte) int { return lookup(out, k, far) }),
		op("lookup_small", func(out, k []byte) int { return lookup(out, k, 8) }),
	}, archControls()...)
}
