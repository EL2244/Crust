//go:build purego && !goexperiment.runtimesecret

package fastp

import (
	"bytes"
	"runtime"
	"testing"
	"unsafe"
)

// soil leaves words with the top bytes of w in the general registers that the compiler hands out.
//
//go:noinline
func soil(n, w uint64) uint64 {
	a, b, c, d, e, f, g, h, i, j, k, l := w, w, w, w, w, w, w, w, w, w, w, w
	for ; n != 0; n-- {
		a, b, c, d, e, f, g, h, i, j, k, l = a+n, b+2, c+3, d+4, e+5, f+6, g+7, h+8, i+9, j+10, k+11, l+12
	}
	return a ^ b ^ c ^ d ^ e ^ f ^ g ^ h ^ i ^ j ^ k ^ l
}

// A signal finds such words in the general registers, but not after zeroArguments, which does not check the stack.
func TestZeroArguments(t *testing.T) {
	if race {
		t.Skip("other code")
	}
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	for _, cleared := range []bool{true, false} {
		least, most := 1<<20, 0
		for range 5 { // another signal can add words, or overwrite them
			b, _ := signalled(func() {
				if soil(1, 0xa5a5a5a5a5a5a500); cleared {
					zeroArguments()
				}
			})
			n := bytes.Count(b, bytes.Repeat([]byte{0xa5}, 7))
			least, most = min(least, n), max(most, n)
		}
		if cleared && least != 0 || !cleared && most == 0 {
			t.Errorf("cleared: %v, %d to %d words", cleared, least, most)
		}
	}
	if code := **(***[16]byte)(unsafe.Pointer(&clearRegisters)); bytes.Contains(code[:], []byte{0x3b, 0x66, 0x10}) { // CMPQ SP or R12, 16(R14)
		t.Error("the stack is checked")
	}
}
