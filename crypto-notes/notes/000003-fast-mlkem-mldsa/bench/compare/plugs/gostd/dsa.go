package main

// #include <stddef.h>
import "C"

import (
	"crypto/mldsa"
)

func opts(c P, cl C.size_t) *mldsa.Options { return &mldsa.Options{Context: string(sl(c, int(cl)))} }

//export fromseed44
func fromseed44(s P) uintptr {
	k, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), sl(s, 32))
	if err != nil {
		return 0
	}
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
	copy(sl(o, 1312), tab[h].(*mldsa.PrivateKey).PublicKey().Bytes())
}

//export sign44
func sign44(h uintptr, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if *(*[32]byte)(r) != [32]byte{} {
		return -1
	} // the public API has rnd = 0 or its own random rnd
	s, err := tab[h].(*mldsa.PrivateKey).SignDeterministic(sl(m, int(ml)), opts(c, cl))
	if err != nil {
		return 0
	}
	copy(sl(o, 2420), s)
	return 1
}

//export verify44
func verify44(pk P, pl C.size_t, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	k, err := mldsa.NewPublicKey(mldsa.MLDSA44(), sl(pk, int(pl)))
	if err != nil {
		return 0
	}
	return bi(mldsa.Verify(k, sl(m, int(ml)), sl(s, int(l)), opts(c, cl)) == nil)
}

//export prep44
func prep44(pk P, pl C.size_t) uintptr {
	k, err := mldsa.NewPublicKey(mldsa.MLDSA44(), sl(pk, int(pl)))
	if err != nil {
		return 0
	}
	return put(k)
}

//export prepverify44
func prepverify44(h uintptr, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	return bi(mldsa.Verify(tab[h].(*mldsa.PublicKey), sl(m, int(ml)), sl(s, int(l)), opts(c, cl)) == nil)
}

//export fromseed65
func fromseed65(s P) uintptr {
	k, err := mldsa.NewPrivateKey(mldsa.MLDSA65(), sl(s, 32))
	if err != nil {
		return 0
	}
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
	copy(sl(o, 1952), tab[h].(*mldsa.PrivateKey).PublicKey().Bytes())
}

//export sign65
func sign65(h uintptr, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if *(*[32]byte)(r) != [32]byte{} {
		return -1
	} // the public API has rnd = 0 or its own random rnd
	s, err := tab[h].(*mldsa.PrivateKey).SignDeterministic(sl(m, int(ml)), opts(c, cl))
	if err != nil {
		return 0
	}
	copy(sl(o, 3309), s)
	return 1
}

//export verify65
func verify65(pk P, pl C.size_t, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	k, err := mldsa.NewPublicKey(mldsa.MLDSA65(), sl(pk, int(pl)))
	if err != nil {
		return 0
	}
	return bi(mldsa.Verify(k, sl(m, int(ml)), sl(s, int(l)), opts(c, cl)) == nil)
}

//export prep65
func prep65(pk P, pl C.size_t) uintptr {
	k, err := mldsa.NewPublicKey(mldsa.MLDSA65(), sl(pk, int(pl)))
	if err != nil {
		return 0
	}
	return put(k)
}

//export prepverify65
func prepverify65(h uintptr, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	return bi(mldsa.Verify(tab[h].(*mldsa.PublicKey), sl(m, int(ml)), sl(s, int(l)), opts(c, cl)) == nil)
}

//export fromseed87
func fromseed87(s P) uintptr {
	k, err := mldsa.NewPrivateKey(mldsa.MLDSA87(), sl(s, 32))
	if err != nil {
		return 0
	}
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
	copy(sl(o, 2592), tab[h].(*mldsa.PrivateKey).PublicKey().Bytes())
}

//export sign87
func sign87(h uintptr, m P, ml C.size_t, c P, cl C.size_t, r, o P) C.int {
	if *(*[32]byte)(r) != [32]byte{} {
		return -1
	} // the public API has rnd = 0 or its own random rnd
	s, err := tab[h].(*mldsa.PrivateKey).SignDeterministic(sl(m, int(ml)), opts(c, cl))
	if err != nil {
		return 0
	}
	copy(sl(o, 4627), s)
	return 1
}

//export verify87
func verify87(pk P, pl C.size_t, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	k, err := mldsa.NewPublicKey(mldsa.MLDSA87(), sl(pk, int(pl)))
	if err != nil {
		return 0
	}
	return bi(mldsa.Verify(k, sl(m, int(ml)), sl(s, int(l)), opts(c, cl)) == nil)
}

//export prep87
func prep87(pk P, pl C.size_t) uintptr {
	k, err := mldsa.NewPublicKey(mldsa.MLDSA87(), sl(pk, int(pl)))
	if err != nil {
		return 0
	}
	return put(k)
}

//export prepverify87
func prepverify87(h uintptr, m P, ml C.size_t, c P, cl C.size_t, s P, l C.size_t) C.int {
	return bi(mldsa.Verify(tab[h].(*mldsa.PublicKey), sl(m, int(ml)), sl(s, int(l)), opts(c, cl)) == nil)
}
