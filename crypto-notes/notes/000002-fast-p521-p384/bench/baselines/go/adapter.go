// Adapter for Go's standard library.  Bare multiplications go through
// filippo.io/nistec, the exported copy of the standard library's internal package.
package main

// #include "../../adapter.h"
import "C"

import (
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"encoding/asn1"
	"math/big"
	"runtime"
	"runtime/cgo"
	"unsafe"

	"filippo.io/nistec"
)

type point[P any] interface {
	SetBytes([]byte) (P, error)
	Bytes() []byte
	Add(P, P) P
	ScalarMult(P, []byte) (P, error)
	ScalarBaseMult([]byte) (P, error)
}

type input struct{ d, k, a, b, q, p, digest, sig []byte }
type state struct {
	run  func(i int) []byte
	done func([]byte) []byte // not timed: to canonical form
	out  []byte
}
type rs struct{ R, S *big.Int }

func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

func each[T any](in []input, f func(*input) T) (out []T) {
	for i := range in {
		out = append(out, f(&in[i]))
	}
	return
}

func prepare[P point[P]](name string, in []input, newPoint func() P, c elliptic.Curve, kx ecdh.Curve) *state {
	n := len(in[0].d)
	s := &state{done: func(b []byte) []byte { return b }}
	points := func() []P { return each(in, func(v *input) P { return must(newPoint().SetBytes(v.p)) }) }
	switch name {
	case "mul_base":
		s.run = func(i int) []byte { return must(newPoint().ScalarBaseMult(in[i].k)).Bytes() }
	case "mul":
		p := points()
		s.run = func(i int) []byte { return must(newPoint().ScalarMult(p[i], in[i].k)).Bytes() }
	case "nothing":
		s.run = func(i int) []byte { return in[i].k }
	case "mul2":
		p := points()
		s.run = func(i int) []byte {
			r := must(newPoint().ScalarBaseMult(in[i].a))
			return r.Add(r, must(newPoint().ScalarMult(p[i], in[i].b))).Bytes()
		}
	case "ecdh":
		k := each(in, func(v *input) *ecdh.PrivateKey { return must(kx.NewPrivateKey(v.k)) })
		s.run = func(i int) []byte { return must(k[i].ECDH(must(kx.NewPublicKey(in[i].p)))) }
	case "sign":
		d := each(in, func(v *input) *ecdsa.PrivateKey { return must(ecdsa.ParseRawPrivateKey(c, v.d)) })
		for i := range d { // the first use of a key fills its cache
			must(ecdsa.SignASN1(rand.Reader, d[i], in[i].digest))
		}
		s.run = func(i int) []byte { return must(ecdsa.SignASN1(rand.Reader, d[i], in[i].digest)) }
		s.done = func(der []byte) []byte {
			var sig rs
			must(asn1.Unmarshal(der, &sig))
			return append(sig.R.FillBytes(make([]byte, n)), sig.S.FillBytes(make([]byte, n))...)
		}
	case "verify":
		q := each(in, func(v *input) *ecdsa.PublicKey { return must(ecdsa.ParseUncompressedPublicKey(c, v.q)) })
		der := each(in, func(v *input) []byte {
			return must(asn1.Marshal(rs{new(big.Int).SetBytes(v.sig[:n]), new(big.Int).SetBytes(v.sig[n:])}))
		})
		verdict := map[bool][]byte{false: {0}, true: {1}}
		s.run = func(i int) []byte { return verdict[ecdsa.VerifyASN1(q[i], in[i].digest, der[i])] }
	case "keygen":
		var k *ecdh.PrivateKey
		s.run = func(int) []byte {
			k = must(kx.GenerateKey(rand.Reader))
			return k.PublicKey().Bytes()
		}
		s.done = func(q []byte) []byte { return append(k.Bytes(), q...) }
	case "ecdhe":
		var q []byte
		s.run = func(i int) []byte {
			k := must(kx.GenerateKey(rand.Reader))
			q = k.PublicKey().Bytes()
			return must(k.ECDH(must(kx.NewPublicKey(in[i].p))))
		}
		s.done = func(x []byte) []byte { return append(x, q...) }
	}
	return s
}

//export goPrepare
func goPrepare(name *C.char, pool *C.struct_bench_input, n C.size_t) C.uintptr_t {
	var in []input
	for _, v := range unsafe.Slice(pool, n) {
		get := func(p *C.uint8_t, n C.size_t) []byte { return C.GoBytes(unsafe.Pointer(p), C.int(n)) }
		in = append(in, input{get(&v.d[0], v.len), get(&v.k[0], v.len), get(&v.a[0], v.len), get(&v.b[0], v.len),
			get(&v.Q[0], 1+2*v.len), get(&v.P[0], 1+2*v.len), get(&v.digest[0], v.digest_len), get(&v.sig[0], 2*v.len)})
	}
	var s *state
	switch op := C.GoString(name); pool.len {
	case 32:
		s = prepare(op, in, nistec.NewP256Point, elliptic.P256(), ecdh.P256())
	case 48:
		s = prepare(op, in, nistec.NewP384Point, elliptic.P384(), ecdh.P384())
	default:
		s = prepare(op, in, nistec.NewP521Point, elliptic.P521(), ecdh.P521())
	}
	return C.uintptr_t(cgo.NewHandle(s))
}

//export goRun
func goRun(h C.uintptr_t, i C.size_t) C.int {
	s := cgo.Handle(h).Value().(*state)
	s.out = s.run(int(i))
	return 0
}

//export goResult
func goResult(h C.uintptr_t, out *C.uint8_t) C.size_t {
	s := cgo.Handle(h).Value().(*state)
	return C.size_t(copy(unsafe.Slice((*byte)(out), 1+3*C.BENCH_MAX), s.done(s.out)))
}

//export goRelease
func goRelease(h C.uintptr_t) { cgo.Handle(h).Delete() }

//export goVersion
func goVersion() *C.char { return C.CString(runtime.Version() + "; filippo.io/nistec v0.0.4") }

func main() {}
