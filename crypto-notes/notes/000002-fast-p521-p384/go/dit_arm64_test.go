//go:build !purego && !goexperiment.runtimesecret

package fastp

import (
	"runtime"
	"testing"

	"fastp/internal/checkasm"

	"golang.org/x/sys/cpu"
)

// Work on secrets runs with DIT set.
func TestDIT(t *testing.T) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	if !cpu.ARM64.HasDIT || standard || race {
		lacks(t, "dit", "no DIT, or other code")
	}
	if checkasm.DIT() != 0 {
		lacks(t, "dit", "DIT is set already")
	}
	defer func(f func()) { clearRegisters = f }(clearRegisters)
	for _, s := range subjects() {
		calls, _ := s.busy()
		for i, call := range calls {
			on, off := 0, 0
			clearRegisters = func() { // runs within the calls and at their end
				if checkasm.DIT() != 0 {
					on++
				} else {
					off++
				}
			}
			if call(); on == 0 || off != 0 {
				t.Errorf("%s, call %d: DIT was set %d times of %d", s.name, i, on, on+off)
			}
		}
	}
}
