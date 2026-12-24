// Adapter for the Go implementation of this note (../../go).
package main

// #include "adapter.h"
import "C"

import (
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"runtime"
	"runtime/cgo"
	"syscall"
	"unsafe"

	"fastp"
)

type input struct{ d, k, a, b, q, p, digest, sig []byte }
type state struct {
	run  func(i int) []byte
	done func([]byte) []byte // not timed: to canonical form
	out  []byte
}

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

func yes(ok bool) []byte {
	if !ok {
		panic("refused")
	}
	return []byte{1}
}

func prepare(name string, in []input, c elliptic.Curve, kx ecdh.Curve) *state {
	s := &state{done: func(b []byte) []byte { return b }}
	pub := func(v *input) *ecdsa.PublicKey { return must(ecdsa.ParseUncompressedPublicKey(c, v.q)) }
	switch name {
	case "nothing":
		s.run = func(i int) []byte { return in[i].k }
	case "ecdh":
		k := each(in, func(v *input) *fastp.PrivateKey { return must(fastp.ParsePrivateKey(c, v.k)) })
		s.run = func(i int) []byte { return must(k[i].ECDHBytes(in[i].p)) }
	case "ecdh_one":
		k := each(in, func(v *input) *fastp.PrivateKey { return must(fastp.ParsePrivateKey(c, v.k)) })
		p := must(fastp.NewPeer(must(kx.NewPublicKey(in[0].p))))
		s.run = func(i int) []byte { return must(k[i].ECDHWith(p)) }
	case "sign":
		d := each(in, func(v *input) *fastp.PrivateKey { return must(fastp.ParsePrivateKey(c, v.d)) })
		s.run = func(i int) []byte { return must(d[i].SignRaw(in[i].digest)) }
	case "verify":
		verdict := map[bool][]byte{false: {0}, true: {1}}
		s.run = func(i int) []byte { return verdict[fastp.VerifyBytes(c, in[i].q, in[i].digest, in[i].sig)] }
	case "verify_one":
		d := must(fastp.ParsePrivateKey(c, in[0].d))
		sig := each(in, func(v *input) []byte { return must(d.SignRaw(v.digest)) })
		q := must(fastp.NewPublicKey(pub(&in[0])))
		yes(!q.VerifyRaw(in[0].digest, sig[1]))
		s.run = func(i int) []byte { return yes(q.VerifyRaw(in[i].digest, sig[i])) }
	case "verify_table":
		q := each(in, func(v *input) *fastp.PublicKey { return must(fastp.NewPublicKey(pub(v))) })
		s.run = func(i int) []byte { return yes(q[i].VerifyRaw(in[i].digest, in[i].sig)) }
	case "prepare_key":
		q := each(in, pub)
		s.run = func(i int) []byte { return yes(must(fastp.NewPublicKey(q[i])) != nil) }
	case "prepare_peer":
		p := each(in, func(v *input) *ecdh.PublicKey { return must(kx.NewPublicKey(v.p)) })
		s.run = func(i int) []byte { return yes(must(fastp.NewPeer(p[i])) != nil) }
	case "keygen":
		var k *fastp.PrivateKey
		var q []byte
		s.run = func(int) []byte { k = must(fastp.GenerateKey(c)); q = k.PublicKeyBytes(); return nil }
		s.done = func([]byte) []byte { return append(k.Bytes(), q...) }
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
	case 48:
		s = prepare(op, in, elliptic.P384(), ecdh.P384())
	default:
		s = prepare(op, in, elliptic.P521(), ecdh.P521())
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

// goAround has speculative store bypass disabled around work on secrets, as ../../go/README.md describes.
//
//export goAround
func goAround() {
	fastp.AroundSecrets(func(begin bool) {
		mode := uintptr(2) // PR_SPEC_ENABLE
		if begin {
			mode = 4 // PR_SPEC_DISABLE
		}
		syscall.RawSyscall6(syscall.SYS_PRCTL, 53, 0, mode, 0, 0, 0)
	})
}

//export goVersion
func goVersion() *C.char { return C.CString(runtime.Version() + "; " + fastp.Implementation()) }

func main() {}
