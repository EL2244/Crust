//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package fastp

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"runtime/debug"
	"strings"
	"testing"
	"unsafe"
)

const painted = 1 << 15

//go:noinline
func paint() {
	var b [painted + 1024]byte
	for i := range b {
		b[i] = 0xa5
	}
	retain(&b[0])
}

// onStack hides from the compiler that it is asked twice for the same address.
//
//go:noinline
func onStack(p *byte) uintptr { return uintptr(unsafe.Pointer(p)) }

// residue returns what f leaves on the stack, from the deepest byte that it wrote. The runtime can shrink a stack for a
// collection that is over, so f runs again if the stack has moved.
//
//go:noinline
func residue(f func()) []byte {
	var here byte
	left := make([]byte, painted)
	for at := uintptr(0); at != onStack(&here); {
		paint()
		at = onStack(&here)
		f()
		copy(left, unsafe.Slice((*byte)(unsafe.Add(unsafe.Pointer(&here), -painted)), painted))
	}
	for left[0] == 0xa5 {
		left = left[1:]
	}
	return left
}

// The functions of planes that do not check the stack reach their units by indirect calls, where the linker stops
// adding up frames. Go leaves such a chain 800 bytes; this counts the closure's frame too.
func TestNoSplitDepth(t *testing.T) {
	if race {
		t.Skip("other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1)) // the stack stays where it is
	for _, im := range implementations {
		f, ok := im.newField(100).(*planes)
		if !ok {
			continue
		}
		d, a, b := vec{8, 21}, vec{32, 21}, vec{56, 3}
		for i, call := range []func(){
			func() { f.mul(d, a, a) }, func() { f.mul(d, a, b) }, func() { f.sqr(d, a) },
			func() { f.add(d, a, a) }, func() { f.sub(d, a, a) }, func() { f.mov(d, a) },
		} {
			depth := painted
			for range 8 { // a preemption writes further down
				depth = min(depth, len(residue(call)))
			}
			if depth > 800 {
				t.Error(im.name, ", call ", i, ": ", depth, " bytes deep")
			}
		}
	}
}

// Calls with secrets stay within the stack that erasing clears, with room for the registers of a preemption, also when
// they make tables and workspaces first.
func TestWiped(t *testing.T) {
	if standard || race {
		t.Skip("other code, or other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1)) // the stack stays where it is
	for i := range configs384 {
		for _, c := range []*curve{
			newCurve(elliptic.P384(), ecdh.P384(), crypto.SHA384, configs384[:i+1]),
			newCurve(elliptic.P521(), ecdh.P521(), crypto.SHA512, configs521[:min(i+1, len(configs521))]),
		} {
			key, private, _ := subject{curve: c}.keys()
			d := private.Bytes()
			digest, g := random(c.hash.Size()), private.PublicKeyBytes()
			sign := func() {
				f, e := c.secret.work.New().(*work), c.digest(digest)
				var nonce words
				f.nonce(&nonce, private, &e, random(32))
				_, _ = private.signWith(f, c.secret.base(), &nonce, &e, make([]byte, 2*c.size))
			}
			for j, f := range []func(){
				sign,
				func() {
					f := c.secretOnce.work.New().(*work)
					c.seen(f, g, new(words).draw())
					private.times(f, &f.once, nil)
				},
				func() { private.times(c.secret.work.New().(*work), c.secret.base(), new(words)) },
				func() { key.D.FillBytes(make([]byte, c.size)) },
				func() { _, _ = ecdsa.ParseRawPrivateKey(c.Curve, d) },
				func() { _, _ = key.Sign(nil, digest[:32], crypto.SHA256) },
			} {
				if depth := len(residue(f)); depth > wiped-1024 {
					t.Errorf("%d bits, call %d: %d bytes deep", c.bits, j, depth)
				}
				left := residue(func() { secretly(f, func() {}) })
				if at := bytes.Index(left, make([]byte, wiped)); at < 0 || at > 64 {
					t.Errorf("%d bits, call %d: zeros from %d on", c.bits, j, at)
				}
			}
			left := residue(func() { _, _ = private.SignRaw(digest) })
			if at := bytes.Index(left, make([]byte, wiped)); at < 0 || at > 64 {
				t.Errorf("%d bits, SignRaw: zeros from %d on", c.bits, at)
			}
		}
	}
}

// A multiple and a signature stay within it also where sums are placed, from all places in a page,
// and go about a page deeper at most.
func TestWipedFromAnyPlace(t *testing.T) {
	if race {
		t.Skip("other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	defer func(was bool) { placeSums = was }(placeSums)
	inTurn(t, func(t *testing.T, c subject) {
		_, private, _ := c.keys()
		f, g := c.secret.work.New().(*work), c.secret.base()
		nonce, e, signature := c.half, c.half, make([]byte, 2*c.size)
		deep := func(call func(), place bool) int {
			placeSums = place
			return len(residue(call))
		}
		var down func(n int)
		down = func(n int) {
			for i, call := range []func(){
				func() { private.times(f, g, new(words)) },
				func() { _, _ = private.signWith(f, g, &nonce, &e, signature) },
			} {
				if depth, plain := deep(call, true), deep(call, false); depth > min(wiped-1024, plain+4096+1024) {
					t.Fatal("call ", i, ": ", depth, " bytes deep, else ", plain)
				}
			}
			if n > 0 {
				down(n - 1)
			}
		}
		zeros()
		down(128)
	})
}

func TestAroundSecretsEndsAfterClearing(t *testing.T) {
	defer func(f func()) { clearRegisters = f; AroundSecrets(nil) }(clearRegisters)
	var calls string
	clearRegisters = func() { calls += "c" }
	AroundSecrets(func(bool) { calls += "|" })
	if secretly(func() {}, func() {}); calls != "|c|" {
		t.Errorf("calls in the order %s", calls)
	}
}

// stain fills a frame, and returns where that was.
//
//go:noinline
func stain() *[4096]byte {
	var b [4096]byte
	for i := range b {
		b[i] = 0xa5
	}
	retain(&b[0])
	at := uintptr(unsafe.Pointer(&b))
	return *(**[4096]byte)(unsafe.Pointer(&at))
}

// The stack is wiped while the goroutine is pinned.
func TestWipedBeforeUnpin(t *testing.T) {
	defer AroundSecrets(nil)
	var stained *[4096]byte
	left := -1
	AroundSecrets(func(begin bool) {
		if !begin {
			left = 0
			for _, b := range stained {
				left += int(b)
			}
		}
	})
	if secretly(func() {}, func() { stained = stain() }); left != 0 {
		t.Error("the stack is not zero when AroundSecrets calls f(false)")
	}
}

// secretly has zeroed the stack just below it before anything else runs.
func TestWipedNear(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	zeros, run := false, []byte(strings.Repeat("\x00", 1024))
	for range 4 { // a preemption can overwrite them
		residue(func() {
			secretly(func() {
				var here byte
				zeros = zeros || bytes.Contains(unsafe.Slice(&here, 8192), run)
			}, func() {})
		})
	}
	if !zeros && !race {
		t.Error("no zeros in the frame of erasing")
	}
}
