//go:build prof

// go build -tags prof : a program that runs every operation for a second and writes the CPU profile that -pgo reads.
package main

// #include <stddef.h>
import "C"

import (
	"os"
	"runtime/pprof"
	"time"
)

func loop(f func()) {
	for t := time.Now(); time.Since(t) < time.Second; {
		f()
	}
}

func init() {
	w, _ := os.Create(os.Args[1])
	b := func() P { return P(new([5000]byte)) }
	seed, z, pk, sk, o, o2 := b(), b(), b(), b(), b(), b()
	for i := range 64 {
		sl(seed, 64)[i] = byte(i*7 + 1)
	}
	n := sl(b(), 64)
	m := P(&n[0])
	pprof.StartCPUProfile(w)
	{
		k := fromseed44(seed)
		pkof44(k, pk)
		loop(func() { n[0]++; free44(fromseed44(m)) })
		loop(func() {
			n[0]++
			if n[0] == 0 {
				n[1]++
			}
			sign44(k, m, 32, z, 0, z, o)
		})
		loop(func() { verify44(pk, 1312, m, 32, z, 0, o, 2420) })
		keygen44(seed, pk, sk)
		loop(func() { free44(import44(sk, 2560)) })
		q := prep44(pk, 1312)
		loop(func() { prepverify44(q, m, 32, z, 0, o, 2420) })
	}
	{
		k := fromseed65(seed)
		pkof65(k, pk)
		loop(func() { n[0]++; free65(fromseed65(m)) })
		loop(func() {
			n[0]++
			if n[0] == 0 {
				n[1]++
			}
			sign65(k, m, 32, z, 0, z, o)
		})
		loop(func() { verify65(pk, 1952, m, 32, z, 0, o, 3309) })
		keygen65(seed, pk, sk)
		loop(func() { free65(import65(sk, 4032)) })
		q := prep65(pk, 1952)
		loop(func() { prepverify65(q, m, 32, z, 0, o, 3309) })
	}
	{
		k := fromseed87(seed)
		pkof87(k, pk)
		loop(func() { n[0]++; free87(fromseed87(m)) })
		loop(func() {
			n[0]++
			if n[0] == 0 {
				n[1]++
			}
			sign87(k, m, 32, z, 0, z, o)
		})
		loop(func() { verify87(pk, 2592, m, 32, z, 0, o, 4627) })
		keygen87(seed, pk, sk)
		loop(func() { free87(import87(sk, 4896)) })
		q := prep87(pk, 2592)
		loop(func() { prepverify87(q, m, 32, z, 0, o, 4627) })
	}
	{
		loop(func() { n[0]++; kem_keygen512(m, pk, sk) })
		kem_keygen512(seed, pk, sk)
		d := kem_dk512(sk, 1632)
		loop(func() { n[0]++; kem_enc1512(pk, 800, m, o, o2) })
		loop(func() { kem_dec512(d, o, 768, o2) })
		loop(func() { kem_dec1512(sk, 1632, o, 768, o2) })
	}
	{
		loop(func() { n[0]++; kem_keygen768(m, pk, sk) })
		kem_keygen768(seed, pk, sk)
		d := kem_dk768(sk, 2400)
		loop(func() { n[0]++; kem_enc1768(pk, 1184, m, o, o2) })
		loop(func() { kem_dec768(d, o, 1088, o2) })
		loop(func() { kem_dec1768(sk, 2400, o, 1088, o2) })
	}
	{
		loop(func() { n[0]++; kem_keygen1024(m, pk, sk) })
		kem_keygen1024(seed, pk, sk)
		d := kem_dk1024(sk, 3168)
		loop(func() { n[0]++; kem_enc11024(pk, 1568, m, o, o2) })
		loop(func() { kem_dec1024(d, o, 1568, o2) })
		loop(func() { kem_dec11024(sk, 3168, o, 1568, o2) })
	}
	pprof.StopCPUProfile()
	w.Close()
}
