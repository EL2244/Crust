//go:build (amd64 || arm64) && !purego

// Package checkasm serves tests. It calls a function in assembly with the registers set, and shows them afterwards.
// On amd64 it needs AVX-512. On arm64 it reaches 128 bits of each vector register, and no predicate of SVE.
package checkasm

import (
	"reflect"
	"runtime"
	"strings"
	"unsafe"
)

// State has the registers, the general ones by their numbers. On amd64 number 4 shows BP, not SP, and masks have 16 bits.
type State struct {
	General [32]uint64
	Flags   uint64
	Masks   [8]uint64 // on arm64 R18, R28 and R29 before the call, which are not set
	Vector  [32][8]uint64
}

//go:noescape
func call(entry uintptr, args *[10]uintptr, before, after *State)

// Call runs the function at entry, in ABI0. Pointers have to be into the heap. It panics if the arguments are written.
// On amd64 BP holds entry.
func Call(entry uintptr, before *State, args ...uintptr) *State {
	var given, left [10]uintptr
	copy(given[:], args)
	after := new(State)
	left = given
	if call(entry, &left, before, after); left != given {
		panic("the arguments are written")
	}
	return after
}

// Filled returns a state whose words come from next.
func Filled(next func() uint64) *State {
	s := new(State)
	words := (*[unsafe.Sizeof(*s) / 8]uint64)(unsafe.Pointer(s))
	for i := range words {
		words[i] = next()
	}
	return s
}

// Entry finds the function in assembly whose name ends in name. A func value would lead through a wrapper, which leaves
// arguments in registers.
func Entry(name string) uintptr {
	here := reflect.ValueOf(Entry).Pointer() &^ 15
	for _, step := range []uintptr{16, ^uintptr(15)} {
		for pc := here; runtime.FuncForPC(pc) != nil; pc += step {
			f := runtime.FuncForPC(pc)
			if file, _ := f.FileLine(f.Entry()); strings.HasSuffix(f.Name(), name) && strings.HasSuffix(file, ".s") {
				return f.Entry()
			}
		}
	}
	panic("no function " + name)
}
