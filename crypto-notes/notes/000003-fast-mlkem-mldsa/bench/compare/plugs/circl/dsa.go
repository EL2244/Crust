package main

// #include <stddef.h>
import "C"

import (
	"github.com/cloudflare/circl/sign/mldsa/mldsa44"
	"github.com/cloudflare/circl/sign/mldsa/mldsa65"
	"github.com/cloudflare/circl/sign/mldsa/mldsa87"
)

// reused by the one-call forms, as a pool would be
var sk44 mldsa44.PrivateKey
var pk44 mldsa44.PublicKey

func sgn44(k *mldsa44.PrivateKey, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if *(*[32]byte)(r) != [32]byte{} { // the public API has rnd = 0 or its own random rnd
		return -1
	}
	return bi(mldsa44.SignTo(k, sl(m, int(ml)), sl(c, int(cl)), false, sl(o, 2420)) == nil)
}

//export keygen44
func keygen44(s, pk, sk P) C.int {
	p, k := mldsa44.NewKeyFromSeed((*[32]byte)(s))
	p.Pack((*[1312]byte)(pk))
	k.Pack((*[2560]byte)(sk))
	return 1
}

//export fromseed44
func fromseed44(s P) uintptr {
	_, k := mldsa44.NewKeyFromSeed((*[32]byte)(s))
	return put(k)
}

//export import44
func import44(b P, l C.size_t) uintptr {
	if l != 2560 {
		return 0
	}
	k := new(mldsa44.PrivateKey)
	k.Unpack((*[2560]byte)(b))
	return put(k)
}

//export free44
func free44(h uintptr) {
	del(h)
}

//export prepfree44
func prepfree44(h uintptr) {
	del(h)
}

//export pkof44
func pkof44(h uintptr, o P) {
	tab[h].(*mldsa44.PrivateKey).Public().(*mldsa44.PublicKey).Pack((*[1312]byte)(o))
}

//export sign44
func sign44(h uintptr, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	return sgn44(tab[h].(*mldsa44.PrivateKey), m, ml, c, cl, r, o)
}

//export sign144
func sign144(b P, l C.size_t, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if l != 2560 {
		return 0
	}
	sk44.Unpack((*[2560]byte)(b))
	return sgn44(&sk44, m, ml, c, cl, r, o)
}

//export verify44
func verify44(pk P, pl C.size_t, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	if pl != 1312 {
		return 0
	}
	pk44.Unpack((*[1312]byte)(pk))
	return bi(mldsa44.Verify(&pk44, sl(m, int(ml)), sl(c, int(cl)), sl(s, int(l))))
}

//export prep44
func prep44(pk P, pl C.size_t) uintptr {
	if pl != 1312 {
		return 0
	}
	k := new(mldsa44.PublicKey)
	k.Unpack((*[1312]byte)(pk))
	return put(k)
}

//export prepverify44
func prepverify44(h uintptr, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	return bi(mldsa44.Verify(tab[h].(*mldsa44.PublicKey), sl(m, int(ml)), sl(c, int(cl)), sl(s, int(l))))
}

// reused by the one-call forms, as a pool would be
var sk65 mldsa65.PrivateKey
var pk65 mldsa65.PublicKey

func sgn65(k *mldsa65.PrivateKey, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if *(*[32]byte)(r) != [32]byte{} { // the public API has rnd = 0 or its own random rnd
		return -1
	}
	return bi(mldsa65.SignTo(k, sl(m, int(ml)), sl(c, int(cl)), false, sl(o, 3309)) == nil)
}

//export keygen65
func keygen65(s, pk, sk P) C.int {
	p, k := mldsa65.NewKeyFromSeed((*[32]byte)(s))
	p.Pack((*[1952]byte)(pk))
	k.Pack((*[4032]byte)(sk))
	return 1
}

//export fromseed65
func fromseed65(s P) uintptr {
	_, k := mldsa65.NewKeyFromSeed((*[32]byte)(s))
	return put(k)
}

//export import65
func import65(b P, l C.size_t) uintptr {
	if l != 4032 {
		return 0
	}
	k := new(mldsa65.PrivateKey)
	k.Unpack((*[4032]byte)(b))
	return put(k)
}

//export free65
func free65(h uintptr) {
	del(h)
}

//export prepfree65
func prepfree65(h uintptr) {
	del(h)
}

//export pkof65
func pkof65(h uintptr, o P) {
	tab[h].(*mldsa65.PrivateKey).Public().(*mldsa65.PublicKey).Pack((*[1952]byte)(o))
}

//export sign65
func sign65(h uintptr, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	return sgn65(tab[h].(*mldsa65.PrivateKey), m, ml, c, cl, r, o)
}

//export sign165
func sign165(b P, l C.size_t, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if l != 4032 {
		return 0
	}
	sk65.Unpack((*[4032]byte)(b))
	return sgn65(&sk65, m, ml, c, cl, r, o)
}

//export verify65
func verify65(pk P, pl C.size_t, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	if pl != 1952 {
		return 0
	}
	pk65.Unpack((*[1952]byte)(pk))
	return bi(mldsa65.Verify(&pk65, sl(m, int(ml)), sl(c, int(cl)), sl(s, int(l))))
}

//export prep65
func prep65(pk P, pl C.size_t) uintptr {
	if pl != 1952 {
		return 0
	}
	k := new(mldsa65.PublicKey)
	k.Unpack((*[1952]byte)(pk))
	return put(k)
}

//export prepverify65
func prepverify65(h uintptr, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	return bi(mldsa65.Verify(tab[h].(*mldsa65.PublicKey), sl(m, int(ml)), sl(c, int(cl)), sl(s, int(l))))
}

// reused by the one-call forms, as a pool would be
var sk87 mldsa87.PrivateKey
var pk87 mldsa87.PublicKey

func sgn87(k *mldsa87.PrivateKey, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if *(*[32]byte)(r) != [32]byte{} { // the public API has rnd = 0 or its own random rnd
		return -1
	}
	return bi(mldsa87.SignTo(k, sl(m, int(ml)), sl(c, int(cl)), false, sl(o, 4627)) == nil)
}

//export keygen87
func keygen87(s, pk, sk P) C.int {
	p, k := mldsa87.NewKeyFromSeed((*[32]byte)(s))
	p.Pack((*[2592]byte)(pk))
	k.Pack((*[4896]byte)(sk))
	return 1
}

//export fromseed87
func fromseed87(s P) uintptr {
	_, k := mldsa87.NewKeyFromSeed((*[32]byte)(s))
	return put(k)
}

//export import87
func import87(b P, l C.size_t) uintptr {
	if l != 4896 {
		return 0
	}
	k := new(mldsa87.PrivateKey)
	k.Unpack((*[4896]byte)(b))
	return put(k)
}

//export free87
func free87(h uintptr) {
	del(h)
}

//export prepfree87
func prepfree87(h uintptr) {
	del(h)
}

//export pkof87
func pkof87(h uintptr, o P) {
	tab[h].(*mldsa87.PrivateKey).Public().(*mldsa87.PublicKey).Pack((*[2592]byte)(o))
}

//export sign87
func sign87(h uintptr, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	return sgn87(tab[h].(*mldsa87.PrivateKey), m, ml, c, cl, r, o)
}

//export sign187
func sign187(b P, l C.size_t, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if l != 4896 {
		return 0
	}
	sk87.Unpack((*[4896]byte)(b))
	return sgn87(&sk87, m, ml, c, cl, r, o)
}

//export verify87
func verify87(pk P, pl C.size_t, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	if pl != 2592 {
		return 0
	}
	pk87.Unpack((*[2592]byte)(pk))
	return bi(mldsa87.Verify(&pk87, sl(m, int(ml)), sl(c, int(cl)), sl(s, int(l))))
}

//export prep87
func prep87(pk P, pl C.size_t) uintptr {
	if pl != 2592 {
		return 0
	}
	k := new(mldsa87.PublicKey)
	k.Unpack((*[2592]byte)(pk))
	return put(k)
}

//export prepverify87
func prepverify87(h uintptr, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	return bi(mldsa87.Verify(tab[h].(*mldsa87.PublicKey), sl(m, int(ml)), sl(c, int(cl)), sl(s, int(l))))
}
