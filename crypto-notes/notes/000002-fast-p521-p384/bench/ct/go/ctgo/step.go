package main

import (
	"encoding/binary"
	"os"
	"runtime"
	"runtime/debug"
	"strconv"
	"syscall"
	"unsafe"

	"fastp"
)

// What the taint tool reads at the first mark.
type area struct {
	in, inLen, mask, work, workLen, out, outLen, want uintptr    // mask: a byte for each input byte, 1 if secret
	signals                                           [3]uintptr // the thread's signal stack, as sigaltstack gives it
}

// stepOne runs the operation once to make tables, then once between the marks. CT_COLD=1 empties the pools and
// uses a new goroutine, so that allocation and the growth of the stack lie between the marks.
func stepOne(op *fastp.CTOp, path string) {
	debug.SetGCPercent(-1)
	t, err := os.ReadFile(path)
	if err != nil {
		die(err)
	}
	size := int(binary.LittleEndian.Uint32(t[4:]))
	record, _ := strconv.Atoi(os.Getenv("CT_RECORD"))
	in, mask := append(make([]byte, 0, 1024), t[8+record*(size+1)+1:][:size]...), make([]byte, 0, 1024)
	for _, c := range op.Inputs {
		n := map[string]int{"P-384": 48, "P-521": 66}[op.Curve]
		if c|32 == 'p' || c|32 == 'q' || c|32 == 'w' {
			n *= 2
		}
		for range n {
			mask = append(mask, byte(^c>>5&1))
		}
	}
	work, out, want := make([]byte, op.WorkLen+64), make([]byte, outMax), make([]byte, outMax)
	call := func(out []byte) int {
		if op.Prepare == nil {
			return op.Run(out, in)
		}
		op.Prepare(work, in)
		smallWipe()
		between()
		return op.Run(out, work)
	}
	first := append([]byte{}, t[9:][:size]...) // the same warm-up for every record
	in, first = first, in
	call(want)
	in = first
	hold = [][]byte{in, mask, work, out, want}
	p := func(b []byte) uintptr { return uintptr(unsafe.Pointer(unsafe.SliceData(b))) }
	a := &area{p(in), uintptr(size), p(mask), p(work), uintptr(len(work)), p(out), outMax, p(want), [3]uintptr{}}
	marked := func() {
		runtime.Gosched() // so that the scheduler does not ask for it soon
		syscall.RawSyscall(syscall.SYS_SIGALTSTACK, 0, uintptr(unsafe.Pointer(&a.signals)), 0)
		begin(a)
		end(call(out))
	}
	if os.Getenv("CT_COLD") == "" {
		marked()
	} else {
		runtime.GC()
		runtime.GC()
		done := make(chan bool)
		go func() { runtime.LockOSThread(); marked(); done <- true }()
		<-done
	}
	runtime.KeepAlive([][]byte{in, mask, work, want})
	os.Stdout.Write(out[:160])
}

var hold [][]byte
var traced = os.Getenv("GOSTEP") != ""

func begin(a *area)
func between()
func end(status int)

// smallWipe clears what the set-up left just below this frame.
//
//go:noinline
func smallWipe() {
	var b [1024]byte
	keepB(&b[0])
}

//go:noinline
func keepB(*byte) {}
