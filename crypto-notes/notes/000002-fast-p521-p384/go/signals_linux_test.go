//go:build amd64 || arm64

package fastp

import (
	"runtime"
	"slices"
	"syscall"
	"testing"
)

// What a signal within the pin leaves on its stack is gone before the pin ends.
func TestSignalStack(t *testing.T) {
	defer AroundSecrets(nil)
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	s, pid, tid := signalStack(), uintptr(syscall.Getpid()), uintptr(syscall.Gettid())
	if iscgo { // wipeSignalStack leaves the stack alone, since it can be C's; in this program only signals use it
		s[0], s[len(s)-1] = 1, 1
		if wipeSignalStack(); s[0] != 1 {
			t.Error("cleared under cgo")
		}
		return
	}
	var within, after uint64 = 0, 1
	AroundSecrets(func(bool) { after = slices.Max(s) })
	for try := 0; try < 5 && after != 0; try++ { // another signal can come between
		secretly(func() {}, func() {
			clear(s)
			_, _, _ = syscall.RawSyscall(syscall.SYS_TGKILL, pid, tid, uintptr(syscall.SIGURG))
			within = slices.Max(s)
		})
	}
	if within == 0 || after != 0 {
		t.Errorf("largest word %x within, %x after", within, after)
	}
	// The top alone decides, and all is cleared.
	top := map[string]int{"amd64": 8, "arm64": 16}[runtime.GOARCH]
	for at, want := range map[int]uint64{len(s) - top - 1: 1, len(s) - top: 0, len(s) - 1: 0} {
		got := 1 - want
		for try := 0; try < 5 && got != want; try++ {
			clear(s)
			s[0], s[at] = 1, 1
			wipeSignalStack()
			got = s[0]
		}
		if got != want || len(s) != 4096 {
			t.Errorf("word %d of %d", at, len(s))
		}
	}
}
