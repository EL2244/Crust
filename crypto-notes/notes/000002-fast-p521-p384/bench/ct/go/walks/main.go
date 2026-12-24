//go:build ct && linux && amd64

// walks EVENT: which loads and which words set off a data-dependent prefetcher (perf readable by user code).
// EVENT is a raw code in hex; on Granite Rapids 114 counts the prefetcher's page walks and 1014 their cycles.
// With 0 no counter is opened and the events read zero.
//
// A load is trained on 24 pointers at a stride, as in train.h. Then one load, at the same code offset modulo 1024,
// reads a zeroed buffer that holds one word at some distance. "fetched" is the share of trials after which the line
// that the word points to is in the cache.
package main

import (
	"encoding/binary"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"unsafe"

	"golang.org/x/sys/unix"
)

type fn func(uintptr) uintptr

var code []byte

func at(i int, s string) fn {
	copy(code[i:], s)
	c := new(uintptr)
	*c = uintptr(unsafe.Pointer(&code[i]))
	return *(*fn)(unsafe.Pointer(&c))
}

func mapAt(a uintptr, n int) []byte {
	flags := uintptr(unix.MAP_PRIVATE | unix.MAP_ANONYMOUS | unix.MAP_POPULATE)
	if a != 0 {
		flags |= unix.MAP_FIXED_NOREPLACE
	}
	r, _, e := unix.RawSyscall6(unix.SYS_MMAP, a, uintptr(n), unix.PROT_READ|unix.PROT_WRITE, flags, ^uintptr(0), 0)
	if e != 0 {
		panic(e)
	}
	return unsafe.Slice((*byte)(unsafe.Add(nil, r)), n)
}

func address(b []byte, i int) uintptr { return uintptr(unsafe.Pointer(&b[i])) }

func main() {
	runtime.LockOSThread()
	code, _ = unix.Mmap(-1, 0, 65536, unix.PROT_READ|unix.PROT_WRITE, unix.MAP_PRIVATE|unix.MAP_ANONYMOUS)
	const offset = 200
	train := at(offset, "\x48\x8b\x00\xe9") // mov (%rax),%rax; jmp 16384
	binary.LittleEndian.PutUint32(code[offset+4:], 16384-offset-8)
	at(16384, "\x48\x8b\x00\xc3") // mov (%rax),%rax; ret
	forms := []struct{ name, code string }{{"mov r64", "\x48\x8b\x00\xc3"}, {"mov r32", "\x8b\x00\xc3"}, {"movzx r8", "\x0f\xb6\x00\xc3"},
		{"movdqu", "\xf3\x0f\x6f\x00\xc3"}, {"vmovdqu ymm", "\xc5\xfe\x6f\x00\xc5\xf8\x77\xc3"}, {"vmovq", "\xc5\xfa\x7e\x00\xc3"},
		{"vpbroadcastq", "\xc4\xe2\x7d\x59\x00\xc5\xf8\x77\xc3"}, {"add r64", "\x48\x03\x00\xc3"}, {"store r64", "\x48\x89\x00\xc3"}, {"none", "\xc3"}}
	const none = 9
	var load []fn
	for i, f := range forms {
		load = append(load, at(offset+1024*(i+1), f.code))
	}
	flush, drain := at(17920, "\x0f\xae\x38\xc3"), at(17984, "\x0f\xae\xf0\xc3")
	timed := at(18048, "\x48\x89\xc1\x0f\xae\xe8\x0f\x31\x0f\xae\xe8\x89\xc6\x48\x8b\x09\x0f\xae\xe8\x0f\x31\x29\xf0\xc3") // one load between two rdtsc
	spin := at(18112, "\xb9\x00\x04\x00\x00\xff\xc9\x75\xfc\xc3")
	unix.Mprotect(code, unix.PROT_READ|unix.PROT_EXEC)
	event, _ := strconv.ParseUint(os.Args[1], 16, 64)
	a := unix.PerfEventAttr{Type: unix.PERF_TYPE_RAW, Config: event, Bits: unix.PerfBitExcludeKernel | unix.PerfBitExcludeHv | unix.PerfBitPinned}
	a.Size = uint32(unsafe.Sizeof(a))
	count := func() uint64 { return 0 }
	if event != 0 {
		fd, err := unix.PerfEventOpen(&a, 0, -1, -1, 0)
		if err != nil {
			panic(err)
		}
		count = func() uint64 { var b [8]byte; unix.Read(fd, b[:]); return binary.LittleEndian.Uint64(b[:]) }
	}
	lines, walk, ring := mapAt(0, 1<<16), mapAt(0, 1<<18), mapAt(0, 1<<18)

	// In trial i the word is word + step·(37i mod 4096); line is the mapped line that word stands for, or 0.
	run := func(trials, stride, misalign, form, distance int, word, step uint64, line uintptr) (fetched, events float64) {
		const base = 1<<17 + 2048
		clear(walk)
		var to [24]uintptr
		for k := range to {
			to[k] = address(lines, (k*37%96*640+64)&^63)
			binary.LittleEndian.PutUint64(walk[base+k*stride:], uint64(to[k]))
		}
		clear(ring)
		before, hits := count(), 0
		for i := range trials {
			more := uint64(i*37%4096) * step
			binary.LittleEndian.PutUint64(ring[base+misalign+distance:], word+more)
			if line != 0 && step == 0 {
				flush(line)
			}
			for _, p := range to {
				flush(p)
			}
			drain(0)
			for k := range to {
				train(address(walk, base+k*stride))
			}
			spin(0)
			load[form](address(ring, base+misalign))
			spin(0)
			if line != 0 && uint32(timed(line+uintptr(more))) < 150 {
				hits++
			}
		}
		return float64(hits) / float64(trials), float64(count()-before) / float64(trials)
	}
	line := address(mapAt(0x5500030000, 1<<16), 0x1240)
	unix.Madvise(mapAt(0x5600000000, 1<<25), unix.MADV_NOHUGEPAGE)

	fmt.Println("# load: fetched at strides 8 and 16, the word 16 strides ahead")
	for f := range forms {
		h8, _ := run(2000, 8, 0, f, 128, uint64(line), 0, line)
		h16, _ := run(2000, 16, 0, f, 256, uint64(line), 0, line)
		fmt.Printf("%s: %.2f %.2f\n", forms[f].name, h8, h16)
	}
	fmt.Println("# misalignment of load and word, mov r64, stride 8: fetched")
	for _, m := range []int{0, 1, 2, 3, 4, 5, 6, 7, 12, 56, 57, 60, 63} {
		h, _ := run(2000, 8, m, 0, 128, uint64(line), 0, line)
		fmt.Printf("%d: %.2f\n", m, h)
	}
	fmt.Println("# stride, misalignment of the load: distances from -600 to 600 at which the word is followed (fetched)")
	for _, s := range []int{8, -8, 16, -16, 24, -24, 12, 20} {
		for _, m := range []int{0, 4, 1, 8, 40} {
			fmt.Print(s, " ", m, ":")
			for d := -600; d <= 600; d += 4 {
				if h, _ := run(100, s, m, 0, d-m&3, uint64(line), 0, line); h > 0.02 {
					fmt.Printf(" %d (%.2f)", d-m&3, h)
				}
			}
			fmt.Println()
		}
	}
	fmt.Println("# stride: fetched, the word 16 strides ahead")
	for _, s := range []int{128, 256, 512, 1024, 2048, -128, -256, -2048, 4096} {
		h, _ := run(100, s, 0, 0, 16*s, uint64(line), 0, line)
		fmt.Printf("%d: %.2f\n", s, h)
	}
	fmt.Println("# first word, step, mapped line: fetched, events a trial, events without the load (stride 8)")
	for _, x := range [][3]uint64{
		{0x5600000040, 1 << 13, 0x5600000040}, {0x5700000040, 1 << 12, 0}, {0x5700000040, 1 << 21, 0},
		{0x570000000040, 1 << 30, 0}, {0x40, 1 << 3, 0}, {0x10000, 1 << 12, 0},
		{0x10000, 1 << 20, 0}, {0x10008, 1 << 16, 0}, {0x10008, 1 << 32, 0},
		{0x800000000040, 1 << 30, 0}, {0x55000000000040, 1 << 30, 0}, {0xffff888000000040, 1 << 21, 0},
		{0x5555555555555555, 1 << 30, 0}, {0x5555555555555555, 1 << 12, 0}, {0x0155000000000040, 1 << 12, 0},
		{0x0255000000000040, 1 << 12, 0}, {0x8055000000000040, 1 << 12, 0}, {0xfe55000000000040, 1 << 12, 0},
		{0xff55000000000040, 1 << 12, 0}, {0x7f55000000000040, 1 << 12, 0}, {0x00aa000000000040, 1 << 12, 0},
		{0x570000000040, 1 << 20, 0}, {0x570000000040, 1 << 28, 0}, {0x570000000040, 1 << 32, 0},
		{0x570000000040, 1 << 35, 0}, {0x40, 1 << 44, 0}, {0x0100005600000040, 1 << 13, 0x5600000040},
		{0x4000005600000040, 1 << 13, 0x5600000040}, {0xffffffffff000000, 1 << 12, 0},
	} {
		h, e := run(2000, 8, 0, 0, 128, x[0], x[1], uintptr(x[2]))
		_, e0 := run(2000, 8, 0, none, 128, x[0], x[1], 0)
		fmt.Printf("%016x %x %x: %.2f %.2f %.2f\n", x[0], x[1], x[2], h, e, e0)
	}
}
