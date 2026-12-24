//go:build amd64 || arm64

package fastp

import (
	"runtime"
	"syscall"
	"unsafe"
)

// iscgo is set if runtime/cgo is linked, or a package that stands in for it. The signal stack can then be that of C.
//
//go:linkname iscgo runtime.iscgo
var iscgo bool

// signalStack returns the stack on which the kernel saves the registers of this thread for a signal. Without cgo it is
// the runtime's, and nothing lives there while Go code runs.
func signalStack() []uint64 {
	var stack struct {
		base        *uint64
		flags, size uintptr
	}
	_, _, _ = syscall.RawSyscall6(syscall.SYS_SIGALTSTACK, 0, uintptr(unsafe.Pointer(&stack)), 0, 0, 0, 0)
	return unsafe.Slice(stack.base, stack.size/8)
}

// wipeSignalStack clears that stack if a signal has come since the last time. The top of a signal's frame is not
// zero, and the word at which the loop stops is no secret: PKRU or the kernel's FP_XSTATE_MAGIC2 on amd64, where the
// frame is aligned to 64 bytes, and the frame pointer on arm64 (under gVisor the signal's number).
func wipeSignalStack() {
	if iscgo {
		return
	}
	s, top := signalStack(), 8
	if runtime.GOARCH == "arm64" {
		top = 16
	}
	for _, w := range s[max(len(s)-top, 0):] {
		if w != 0 {
			clear(s)
			break
		}
	}
}
