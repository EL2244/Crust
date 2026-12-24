package fastp

import (
	"crypto"
	"reflect"
	"runtime"
	"unsafe"
)

// On amd64 a generator, the state at h and the frames below nonce lie at different offsets in a page, in this order
// (secrets.go; TestOffsets).
const hashFrom, hashRoom, stackStep = unsafe.Sizeof(generator{}), 512, 1024

// offset says how far p lies behind g in a page of 4,096 bytes.
func (g *generator) offset(p uintptr) uintptr { return (p - uintptr(unsafe.Pointer(g))) % 4096 }

// placeHash gives g a hash function that fits. Go allocates its state in 224 bytes, and one in 14 fits unless other
// generators hold those. After 2^14 the last is kept.
func (g *generator) placeHash(h crypto.Hash) {
	var passed []savedHash // kept, so that a collection does not hand out their places again
	for range 1 << 14 {
		g.h = newHash(h)
		if runtime.GOARCH != "amd64" || g.offset(reflect.ValueOf(g.h).Pointer())-hashFrom <= hashRoom-224 {
			return
		}
		passed = append(passed, g.h) //nolint:SA4010 // never read: it keeps the values alive
	}
}

// Planes start on a page, and the upper part of a page takes fewer of their stores. So on Zen 4 the frames of a secret
// sum, from which addresses are loaded between units, begin where one page ends: within sumRoom below the offset
// sumTop, which was chosen by timing (TestSumPlace).
const sumTop, sumRoom = 192, 320

var placeSums bool // set in ifma_amd64.go
