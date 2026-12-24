package main

// #include <stdint.h>
// #include <stddef.h>
import "C"

import "unsafe"

type P = unsafe.Pointer

func sl(p P, n int) []byte { return unsafe.Slice((*byte)(p), n) }
func bi(ok bool) C.int {
	if ok {
		return 1
	}
	return 0
}

// Handles are indices into a table (C may not hold Go pointers). The harness is single-threaded: no lock.
var tab = []any{nil}
var idle []uintptr

func put(v any) uintptr {
	if n := len(idle); n > 0 {
		h := idle[n-1]
		idle = idle[:n-1]
		tab[h] = v
		return h
	}
	tab = append(tab, v)
	return uintptr(len(tab) - 1)
}
func del(h uintptr) { tab[h] = nil; idle = append(idle, h) }

//export plug_nop
func plug_nop() {}

func main() {}
