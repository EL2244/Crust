package main

import (
	"os"
	"unsafe"

	"golang.org/x/sys/unix"
)

func openCounter() {
	a := unix.PerfEventAttr{Type: unix.PERF_TYPE_HARDWARE, Config: unix.PERF_COUNT_HW_CPU_CYCLES, Ext1: userAccess,
		Bits: unix.PerfBitPinned | unix.PerfBitExcludeKernel | unix.PerfBitExcludeHv}
	a.Size = uint32(unsafe.Sizeof(a))
	fd, err := unix.PerfEventOpen(&a, 0, -1, -1, 0)
	if err != nil {
		return
	}
	b, err := unix.Mmap(fd, 0, os.Getpagesize(), unix.PROT_READ, unix.MAP_SHARED)
	if err != nil {
		return
	}
	if p := (*unix.PerfEventMmapPage)(unsafe.Pointer(&b[0])); p.Capabilities&4 != 0 && p.Index != 0 { // cap_user_rdpmc
		counter, clock = unsafe.Pointer(p), 1
	}
}

func pin(cpus ...int) {
	var set unix.CPUSet
	for _, c := range cpus {
		set.Set(c)
	}
	if unix.SchedSetaffinity(0, &set) != nil {
		die("cannot pin")
	}
}

// bypass disables speculative store bypass for the thread, or enables it again.
func bypass(off bool) bool {
	how := uintptr(unix.PR_SPEC_ENABLE)
	if off {
		how = unix.PR_SPEC_DISABLE
	}
	_, _, e := unix.RawSyscall6(unix.SYS_PRCTL, unix.PR_SET_SPECULATION_CTRL, unix.PR_SPEC_STORE_BYPASS, how, 0, 0, 0)
	return e == 0
}

func bypassOff() bool {
	ssb, err := unix.PrctlRetInt(unix.PR_GET_SPECULATION_CTRL, unix.PR_SPEC_STORE_BYPASS, 0, 0, 0)
	return err == nil && ssb&(unix.PR_SPEC_DISABLE|unix.PR_SPEC_FORCE_DISABLE) != 0
}

const coarse = false

func right(string) bool { return true }
func integers(uint64)   {}

const far = 4160 // the stride of lookup_large
