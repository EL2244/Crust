package fastp

import (
	"sync/atomic"
	_ "unsafe" // for go:linkname
)

// Between these calls the runtime does not stop the goroutine. It must not wait there, and a panic ends the program.
// sync.Pool works the same way. Go keeps both names for other packages, but discourages their use (go.dev/issue/67401).

//go:linkname procPin runtime.procPin
func procPin() int

//go:linkname procUnpin runtime.procUnpin
func procUnpin()

var around atomic.Pointer[func(begin bool)]

// AroundSecrets has f(true) run when a call has pinned its goroutine to the thread, and f(false) before it is released,
// after all is cleared. This is the place to change a setting of the thread, such as speculative store bypass. The two
// calls do not enclose the drawing of random bytes, the making of a peer's tables, or the reading in [NewPrivateKey].
// Where the standard library signs, computes ECDH or makes a key, they enclose that as well, with the goroutine locked
// to the thread but not pinned. Up to 512 goroutines are there at a time, and others wait, so a replaced rand.Reader
// must not call this package from there. A method can make several pairs of calls. f must not wait, panic, start a
// goroutine, call this package or use more than a few KiB of stack. A nil f ends this.
func AroundSecrets(f func(begin bool)) { around.Store(&f) }

// pin returns the function that unpin has to tell.
//
//go:noinline
func pin() (f func(begin bool)) {
	procPin()
	if p := around.Load(); p != nil && *p != nil {
		f = *p
		f(true)
	}
	return f
}

//go:noinline
func unpin(f func(begin bool)) {
	wipeSignalStack()
	if f != nil {
		f(false)
	}
	procUnpin()
}
