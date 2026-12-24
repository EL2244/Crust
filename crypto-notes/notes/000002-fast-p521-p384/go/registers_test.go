//go:build linux && (amd64 || (arm64 && !purego)) && !goexperiment.runtimesecret

package fastp

import (
	"bytes"
	"runtime"
	"syscall"
	"testing"
	"unsafe"

	"golang.org/x/sys/cpu"
)

// signalled returns the stack on which the kernel has saved the registers for a signal right after f, and the place of a mark.
func signalled(f func()) (b []byte, at int) {
	var stack struct {
		base        *byte
		flags, size uintptr
	}
	_, _, _ = syscall.RawSyscall(syscall.SYS_SIGALTSTACK, 0, uintptr(unsafe.Pointer(&stack)), 0)
	b, pid, tid := unsafe.Slice(stack.base, stack.size), uintptr(syscall.Getpid()), uintptr(syscall.Gettid())
	clear(b)
	f()
	_, _, _ = syscall.RawSyscall(syscall.SYS_TGKILL, pid, tid, uintptr(syscall.SIGURG))
	return b, bytes.LastIndex(b, []byte(map[string]string{"amd64": "SXPF", "arm64": "\x01\x80PF"}[runtime.GOARCH]))
}

// saved returns the vector registers among them, with some 20 bytes of headers.
func saved(t *testing.T, f func()) []byte {
	b, at := signalled(f)
	for range 10 { // another signal can come during the search
		if at < 0 {
			b, at = signalled(f)
		}
	}
	if at < 0 {
		lacks(t, "frame", "no frame of a known form")
	}
	if runtime.GOARCH == "arm64" {
		return b[at:][:528] // struct fpsimd_context
	}
	return b[at-464+160:] // the area of XSAVE has this mark at byte 464, and X0 at 160
}

// Calls leave zeros in the vector registers, but not without clearRegisters.
func TestRegisters(t *testing.T) {
	if standard || race {
		t.Skip("other code")
	}
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	defer func(f func()) { clearRegisters = f }(clearRegisters)
	for _, cleared := range []bool{true, false} {
		for _, s := range subjects() {
			_, private, _ := s.keys()
			digest, least := random(s.hash.Size()), 1<<20
			for range 5 { // the scheduler can come between
				left := saved(t, func() { _, _ = private.SignRaw(digest) })
				least = min(least, len(left)-bytes.Count(left, []byte{0}))
			}
			if least <= 32 != cleared {
				t.Errorf("%s, cleared %v: %d bytes are not zero", s.name, cleared, least)
			}
		}
		clearRegisters = func() {}
	}
	calls := 0
	clearRegisters = func() { calls++ }
	key, private, _ := subjects()[0].keys()
	dh, _ := key.PublicKey.ECDH()
	d := private.Bytes()
	calls = 0
	_, _ = private.SignRaw(d)
	_, _ = private.ECDH(dh)
	if _, _ = private.c.parsePrivateKey(d); calls != 6 { // after the secret is read, and at the end
		t.Error(calls, " calls")
	}
}

// After wipe and the clear of planes, the vector registers do not depend on what went before.
func TestOverwritten(t *testing.T) {
	if standard || race || Implementation() == "go" {
		t.Skip("other code")
	}
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	checked := 0
	for _, s := range subjects() {
		w := s.secret.work.New().(*work)
		var calls []func()
		if cpu.X86.HasAVX && cpu.X86.HasAVX2 && cpu.X86.HasBMI2 || cpu.ARM64.HasSHA512 { // else the hash uses no vectors, and clearRegisters does it all
			calls = append(calls, func() { w.h.Write(random(128)); w.save(&w.pads[1]); w.wipe() })
		}
		if f, ok := w.field.(*planes); ok {
			calls = append(calls, func() {
				for i := 4; i < 12; i++ {
					f.set(i, *new(words).setBytes(random(s.size - 1)))
				}
				f.mul(vec{12, 4}, vec{4, 4}, vec{8, 4})
				f.add(vec{12, 4}, vec{12, 4}, vec{8, 4})
				f.clear()
			})
		}
		for i, call := range calls {
			checked++
			same := false
			for range 10 { // the scheduler can come between
				clearRegisters()
				first := bytes.Clone(saved(t, call))
				clearRegisters()
				same = same || bytes.Equal(first, saved(t, call))
			}
			if !same {
				t.Errorf("%s, call %d", s.name, i)
			}
		}
	}
	if checked == 0 {
		t.Skip("nothing to check on this processor")
	}
}
