package main

import (
	"fmt"
	"os"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"unsafe"

	"fastp"
	"golang.org/x/sys/unix"
)

var scattered [][]byte

// aim is aim.c: TABLE CALLS STRIDE (modulo 2^16; 0: no training), then -h for SSBD through AroundSecrets.
func aim(op *fastp.CTOp, a []string) {
	calls, _ := strconv.Atoi(a[1])
	stride, _ := strconv.Atoi(a[2])
	stride = int(int16(stride))
	if slices.Contains(a, "-h") {
		if !(bypass(true) && bypass(false)) {
			die("cannot set SSBD")
		}
		fastp.AroundSecrets(func(begin bool) { bypass(begin) })
	}
	seedWith(uint64(os.Getpid()))
	debug.SetGCPercent(-1)
	for range 400 { // the workspaces lie elsewhere in each process
		scattered = append(scattered, make([]byte, 8<<(rnd()%12)+rnd()%512))
	}
	const base = 0x3c5a10000000
	unix.Syscall6(unix.SYS_MMAP, base, 1<<20, unix.PROT_READ|unix.PROT_WRITE, unix.MAP_PRIVATE|unix.MAP_ANONYMOUS|unix.MAP_FIXED_NOREPLACE, ^uintptr(0), 0)
	unix.Syscall(unix.SYS_MADVISE, base, 1<<20, unix.MADV_NOHUGEPAGE)
	line := func(j int) *uintptr { return (*uintptr)(unsafe.Add(nil, base+j*0x11000+0x840)) } // in no table, which the prefetcher could read
	for j := range 9 {
		*line(j) = 1
	}
	t, _ := os.ReadFile(a[0])
	length, at := max(256, op.WorkLen), 1<<17+int(rnd()&4095&^63)
	work, out := pages[byte](1 << 18)[at:at+length:at+length], pages[byte](1 << 17)[1<<16:][:outMax]
	records := make([][]byte, len(t)/256)
	for i := range records {
		op.Prepare(work, t[256*i:][:256])
		records[i] = append(pages[byte](length)[:0], work...)
	}
	clear(t)
	grow()
	deeper(int(rnd()%256), func() {
		for first := 0; first < 1024; first += 16 {
			if pairs = nil; stride != 0 {
				makePairs(fmt.Sprint(first, ",16,", stride))
			} else {
				makePairs("")
				first = -1
			}
			for form := range len(records) / 8 {
				var hits [9]int
				good := 0
				for i := range calls {
					copy(work, records[8*form+i&7])
					for j := range 9 {
						flush(line(j))
					}
					prime()
					drain(nil)
					chain()
					if op.Run(out, work) == 0 {
						good++
					}
					drain(nil)
					for k := range 9 {
						j := (4*k + i) % 9
						t := ticks()
						sink += int(*line(j))
						if ticks()-t < 200 {
							hits[j]++
						}
					}
				}
				fmt.Print(form, " ", first, " ", good)
				for _, h := range hits {
					fmt.Print(" ", h)
				}
				fmt.Println()
			}
			if first < 0 {
				break
			}
			runtime.GC()
		}
	})
}
