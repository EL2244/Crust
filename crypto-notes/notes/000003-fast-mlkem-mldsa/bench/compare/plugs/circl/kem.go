package main

// #include <stddef.h>
import "C"

import (
	"github.com/cloudflare/circl/kem/mlkem/mlkem1024"
	"github.com/cloudflare/circl/kem/mlkem/mlkem512"
	"github.com/cloudflare/circl/kem/mlkem/mlkem768"
)

//export kem_keygen512
func kem_keygen512(s, ek, dk P) C.int {
	p, d := mlkem512.NewKeyFromSeed(sl(s, 64))
	p.Pack(sl(ek, 800))
	d.Pack(sl(dk, 1632))
	return 1
}

//export kem_ek512
func kem_ek512(ek P, l C.size_t) uintptr {
	p := new(mlkem512.PublicKey)
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	return put(p)
}

//export kem_prep512
func kem_prep512(ek P, l C.size_t) uintptr {
	p := new(mlkem512.PublicKey)
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	return put(p)
}

//export kem_ekfree512
func kem_ekfree512(h uintptr) {
	del(h)
}

//export kem_pfree512
func kem_pfree512(h uintptr) {
	del(h)
}

//export kem_dkfree512
func kem_dkfree512(h uintptr) {
	del(h)
}

//export kem_enc512
func kem_enc512(h uintptr, m, ct, ss P) C.int {
	tab[h].(*mlkem512.PublicKey).EncapsulateTo(sl(ct, 768), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_penc512
func kem_penc512(h uintptr, m, ct, ss P) C.int {
	tab[h].(*mlkem512.PublicKey).EncapsulateTo(sl(ct, 768), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_enc1512
func kem_enc1512(ek P, l C.size_t, m, ct, ss P) C.int {
	var p mlkem512.PublicKey
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	p.EncapsulateTo(sl(ct, 768), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_dk512
func kem_dk512(dk P, l C.size_t) uintptr {
	d := new(mlkem512.PrivateKey)
	if d.Unpack(sl(dk, int(l))) != nil {
		return 0
	}
	return put(d)
}

//export kem_dec512
func kem_dec512(h uintptr, ct P, l C.size_t, ss P) C.int {
	if l != 768 {
		return 0
	}
	tab[h].(*mlkem512.PrivateKey).DecapsulateTo(sl(ss, 32), sl(ct, 768))
	return 1
}

//export kem_dec1512
func kem_dec1512(dk P, dl C.size_t, ct P, l C.size_t, ss P) C.int {
	var d mlkem512.PrivateKey
	if l != 768 || d.Unpack(sl(dk, int(dl))) != nil {
		return 0
	}
	d.DecapsulateTo(sl(ss, 32), sl(ct, 768))
	return 1
}

//export kem_kgdec512
func kem_kgdec512(s, ek, ct P, l C.size_t, ss P) C.int {
	if l != 768 {
		return 0
	}
	p, d := mlkem512.NewKeyFromSeed(sl(s, 64))
	p.Pack(sl(ek, 800))
	d.DecapsulateTo(sl(ss, 32), sl(ct, 768))
	return 1
}

//export kem_keygen768
func kem_keygen768(s, ek, dk P) C.int {
	p, d := mlkem768.NewKeyFromSeed(sl(s, 64))
	p.Pack(sl(ek, 1184))
	d.Pack(sl(dk, 2400))
	return 1
}

//export kem_ek768
func kem_ek768(ek P, l C.size_t) uintptr {
	p := new(mlkem768.PublicKey)
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	return put(p)
}

//export kem_prep768
func kem_prep768(ek P, l C.size_t) uintptr {
	p := new(mlkem768.PublicKey)
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	return put(p)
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
	tab[h].(*mlkem768.PublicKey).EncapsulateTo(sl(ct, 1088), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_penc768
func kem_penc768(h uintptr, m, ct, ss P) C.int {
	tab[h].(*mlkem768.PublicKey).EncapsulateTo(sl(ct, 1088), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_enc1768
func kem_enc1768(ek P, l C.size_t, m, ct, ss P) C.int {
	var p mlkem768.PublicKey
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	p.EncapsulateTo(sl(ct, 1088), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_dk768
func kem_dk768(dk P, l C.size_t) uintptr {
	d := new(mlkem768.PrivateKey)
	if d.Unpack(sl(dk, int(l))) != nil {
		return 0
	}
	return put(d)
}

//export kem_dec768
func kem_dec768(h uintptr, ct P, l C.size_t, ss P) C.int {
	if l != 1088 {
		return 0
	}
	tab[h].(*mlkem768.PrivateKey).DecapsulateTo(sl(ss, 32), sl(ct, 1088))
	return 1
}

//export kem_dec1768
func kem_dec1768(dk P, dl C.size_t, ct P, l C.size_t, ss P) C.int {
	var d mlkem768.PrivateKey
	if l != 1088 || d.Unpack(sl(dk, int(dl))) != nil {
		return 0
	}
	d.DecapsulateTo(sl(ss, 32), sl(ct, 1088))
	return 1
}

//export kem_kgdec768
func kem_kgdec768(s, ek, ct P, l C.size_t, ss P) C.int {
	if l != 1088 {
		return 0
	}
	p, d := mlkem768.NewKeyFromSeed(sl(s, 64))
	p.Pack(sl(ek, 1184))
	d.DecapsulateTo(sl(ss, 32), sl(ct, 1088))
	return 1
}

//export kem_keygen1024
func kem_keygen1024(s, ek, dk P) C.int {
	p, d := mlkem1024.NewKeyFromSeed(sl(s, 64))
	p.Pack(sl(ek, 1568))
	d.Pack(sl(dk, 3168))
	return 1
}

//export kem_ek1024
func kem_ek1024(ek P, l C.size_t) uintptr {
	p := new(mlkem1024.PublicKey)
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	return put(p)
}

//export kem_prep1024
func kem_prep1024(ek P, l C.size_t) uintptr {
	p := new(mlkem1024.PublicKey)
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	return put(p)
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
	tab[h].(*mlkem1024.PublicKey).EncapsulateTo(sl(ct, 1568), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_penc1024
func kem_penc1024(h uintptr, m, ct, ss P) C.int {
	tab[h].(*mlkem1024.PublicKey).EncapsulateTo(sl(ct, 1568), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_enc11024
func kem_enc11024(ek P, l C.size_t, m, ct, ss P) C.int {
	var p mlkem1024.PublicKey
	if p.Unpack(sl(ek, int(l))) != nil {
		return 0
	}
	p.EncapsulateTo(sl(ct, 1568), sl(ss, 32), sl(m, 32))
	return 1
}

//export kem_dk1024
func kem_dk1024(dk P, l C.size_t) uintptr {
	d := new(mlkem1024.PrivateKey)
	if d.Unpack(sl(dk, int(l))) != nil {
		return 0
	}
	return put(d)
}

//export kem_dec1024
func kem_dec1024(h uintptr, ct P, l C.size_t, ss P) C.int {
	if l != 1568 {
		return 0
	}
	tab[h].(*mlkem1024.PrivateKey).DecapsulateTo(sl(ss, 32), sl(ct, 1568))
	return 1
}

//export kem_dec11024
func kem_dec11024(dk P, dl C.size_t, ct P, l C.size_t, ss P) C.int {
	var d mlkem1024.PrivateKey
	if l != 1568 || d.Unpack(sl(dk, int(dl))) != nil {
		return 0
	}
	d.DecapsulateTo(sl(ss, 32), sl(ct, 1568))
	return 1
}

//export kem_kgdec1024
func kem_kgdec1024(s, ek, ct P, l C.size_t, ss P) C.int {
	if l != 1568 {
		return 0
	}
	p, d := mlkem1024.NewKeyFromSeed(sl(s, 64))
	p.Pack(sl(ek, 1568))
	d.DecapsulateTo(sl(ss, 32), sl(ct, 1568))
	return 1
}
