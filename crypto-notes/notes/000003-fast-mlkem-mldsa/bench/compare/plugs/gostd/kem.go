package main

// #include <stddef.h>
import "C"

import (
	"crypto/mlkem"
	"unsafe"
)

// Encapsulate draws m itself, and mlkemtest.Encapsulate* parses the key again on each call. EncapsulateInternal is the
// method that mlkemtest calls: Encapsulate with the given m. It is reached by linkname (-ldflags=-checklinkname=0).

//go:linkname encInt768 crypto/internal/fips140/mlkem.(*EncapsulationKey768).EncapsulateInternal
func encInt768(ek unsafe.Pointer, m *[32]byte) (k, c []byte)

func enc768(e *mlkem.EncapsulationKey768, m, ct, ss P) C.int {
	k, c := encInt768(*(*P)(P(e)), (*[32]byte)(m))
	copy(sl(ct, 1088), c)
	copy(sl(ss, 32), k)
	return 1
}

func dec768(d *mlkem.DecapsulationKey768, ct P, l C.size_t, ss P) C.int {
	k, err := d.Decapsulate(sl(ct, int(l)))
	if err != nil {
		return 0
	}
	copy(sl(ss, 32), k)
	return 1
}

//export kem_keygen768
func kem_keygen768(s, ek, dk P) C.int {
	d, err := mlkem.NewDecapsulationKey768(sl(s, 64))
	if err != nil {
		return 0
	}
	copy(sl(ek, 1184), d.EncapsulationKey().Bytes())
	return 1
}

//export kem_ek768
func kem_ek768(ek P, l C.size_t) uintptr {
	e, err := mlkem.NewEncapsulationKey768(sl(ek, int(l)))
	if err != nil {
		return 0
	}
	return put(e)
}

//export kem_prep768
func kem_prep768(ek P, l C.size_t) uintptr {
	e, err := mlkem.NewEncapsulationKey768(sl(ek, int(l)))
	if err != nil {
		return 0
	}
	return put(e)
}

//export kem_ekfree768
func kem_ekfree768(h uintptr) {
	del(h)
}

//export kem_pfree768
func kem_pfree768(h uintptr) {
	del(h)
}

//export kem_dkfree768
func kem_dkfree768(h uintptr) {
	del(h)
}

//export kem_enc768
func kem_enc768(h uintptr, m, ct, ss P) C.int {
	return enc768(tab[h].(*mlkem.EncapsulationKey768), m, ct, ss)
}

//export kem_penc768
func kem_penc768(h uintptr, m, ct, ss P) C.int {
	return enc768(tab[h].(*mlkem.EncapsulationKey768), m, ct, ss)
}

//export kem_enc1768
func kem_enc1768(ek P, l C.size_t, m, ct, ss P) C.int {
	e, err := mlkem.NewEncapsulationKey768(sl(ek, int(l)))
	if err != nil {
		return 0
	}
	return enc768(e, m, ct, ss)
}

//export kem_dkseed768
func kem_dkseed768(s P) uintptr {
	d, err := mlkem.NewDecapsulationKey768(sl(s, 64))
	if err != nil {
		return 0
	}
	return put(d)
}

//export kem_dec768
func kem_dec768(h uintptr, ct P, l C.size_t, ss P) C.int {
	return dec768(tab[h].(*mlkem.DecapsulationKey768), ct, l, ss)
}

//export kem_kgdec768
func kem_kgdec768(s, ek, ct P, l C.size_t, ss P) C.int {
	d, err := mlkem.NewDecapsulationKey768(sl(s, 64))
	if err != nil {
		return 0
	}
	copy(sl(ek, 1184), d.EncapsulationKey().Bytes())
	return dec768(d, ct, l, ss)
}

//go:linkname encInt1024 crypto/internal/fips140/mlkem.(*EncapsulationKey1024).EncapsulateInternal
func encInt1024(ek unsafe.Pointer, m *[32]byte) (k, c []byte)

func enc1024(e *mlkem.EncapsulationKey1024, m, ct, ss P) C.int {
	k, c := encInt1024(*(*P)(P(e)), (*[32]byte)(m))
	copy(sl(ct, 1568), c)
	copy(sl(ss, 32), k)
	return 1
}

func dec1024(d *mlkem.DecapsulationKey1024, ct P, l C.size_t, ss P) C.int {
	k, err := d.Decapsulate(sl(ct, int(l)))
	if err != nil {
		return 0
	}
	copy(sl(ss, 32), k)
	return 1
}

//export kem_keygen1024
func kem_keygen1024(s, ek, dk P) C.int {
	d, err := mlkem.NewDecapsulationKey1024(sl(s, 64))
	if err != nil {
		return 0
	}
	copy(sl(ek, 1568), d.EncapsulationKey().Bytes())
	return 1
}

//export kem_ek1024
func kem_ek1024(ek P, l C.size_t) uintptr {
	e, err := mlkem.NewEncapsulationKey1024(sl(ek, int(l)))
	if err != nil {
		return 0
	}
	return put(e)
}

//export kem_prep1024
func kem_prep1024(ek P, l C.size_t) uintptr {
	e, err := mlkem.NewEncapsulationKey1024(sl(ek, int(l)))
	if err != nil {
		return 0
	}
	return put(e)
}

//export kem_ekfree1024
func kem_ekfree1024(h uintptr) {
	del(h)
}

//export kem_pfree1024
func kem_pfree1024(h uintptr) {
	del(h)
}

//export kem_dkfree1024
func kem_dkfree1024(h uintptr) {
	del(h)
}

//export kem_enc1024
func kem_enc1024(h uintptr, m, ct, ss P) C.int {
	return enc1024(tab[h].(*mlkem.EncapsulationKey1024), m, ct, ss)
}

//export kem_penc1024
func kem_penc1024(h uintptr, m, ct, ss P) C.int {
	return enc1024(tab[h].(*mlkem.EncapsulationKey1024), m, ct, ss)
}

//export kem_enc11024
func kem_enc11024(ek P, l C.size_t, m, ct, ss P) C.int {
	e, err := mlkem.NewEncapsulationKey1024(sl(ek, int(l)))
	if err != nil {
		return 0
	}
	return enc1024(e, m, ct, ss)
}

//export kem_dkseed1024
func kem_dkseed1024(s P) uintptr {
	d, err := mlkem.NewDecapsulationKey1024(sl(s, 64))
	if err != nil {
		return 0
	}
	return put(d)
}

//export kem_dec1024
func kem_dec1024(h uintptr, ct P, l C.size_t, ss P) C.int {
	return dec1024(tab[h].(*mlkem.DecapsulationKey1024), ct, l, ss)
}

//export kem_kgdec1024
func kem_kgdec1024(s, ek, ct P, l C.size_t, ss P) C.int {
	d, err := mlkem.NewDecapsulationKey1024(sl(s, 64))
	if err != nil {
		return 0
	}
	copy(sl(ek, 1568), d.EncapsulationKey().Bytes())
	return dec1024(d, ct, l, ss)
}
