package fastp

import (
	"crypto"
	"reflect"
	"runtime"
	"runtime/debug"
	"slices"
	"testing"
	"unsafe"
)

// watched notes at each step whether spare has been cleared since the last one.
type watched struct {
	savedHash
	spare   *uint64
	drained []bool
}

func (h *watched) note() {
	h.drained = append(h.drained, *h.spare == 0)
	*h.spare = 1
}

func (h *watched) Write(b []byte) (int, error) { h.note(); return h.savedHash.Write(b) }
func (h *watched) AppendBinary(b []byte) ([]byte, error) {
	h.note()
	return h.savedHash.AppendBinary(b)
}
func (h *watched) UnmarshalBinary(b []byte) error { h.note(); return h.savedHash.UnmarshalBinary(b) }

func drains() bool {
	word := uint64(1)
	drain(&word)
	return word == 0
}

// Zeros follow secrets wherever drain stores them. TestTraces counts the stores.
func TestDrains(t *testing.T) {
	defer func(was bool) { intel = was }(intel)
	on := drains()
	inTurn(t, func(t *testing.T, c subject) {
		f := c.secret.work.New().(*work)
		h := &watched{savedHash: f.h, spare: &f.spare}
		f.h = h
		for _, intel = range []bool{false, true} {
			more := on && !intel
			h.note()
			h.drained = nil
			f.setKey()                 // write, save, twice
			f.finish(&f.pads[0], 0, 0) // load, write, save
			f.mac(&f.v, 0, nil, nil)   // that twice
			h.note()
			c.multiple(f, c.secret.base(), &c.half, nil, false)
			h.note()
			if want := []bool{false, on, on, on, on, more, on, more, more, on, more, more, on, on, on}; !slices.Equal(h.drained, want) {
				t.Error(intel, h.drained)
			}
		}
		_, key, _ := c.keys()
		h.note()
		h.drained = nil
		if f.derive(new(words), key, new(words), nil); h.drained[0] != on {
			t.Error("no drain after the key is laid out")
		}
	})
}

// paced notes at each block whether its generator drains slowly.
type paced struct {
	savedHash
	g      *generator
	slowly []bool
}

func (h *paced) Write(b []byte) (int, error) {
	h.slowly = append(h.slowly, h.g.slowly)
	return h.savedHash.Write(b)
}

// Nonces without random bytes drain slowly, except on Intel's cores, up to the wipe. TestTraces counts the stores.
func TestSlowly(t *testing.T) {
	defer func(was bool) { intel = was }(intel)
	inTurn(t, func(t *testing.T, c subject) {
		_, key, _ := c.keys()
		f := c.secret.work.New().(*work)
		h := &paced{savedHash: f.h, g: &f.generator}
		f.h = h
		for _, intel = range []bool{false, true} {
			for _, further := range [][]byte{nil, {}, {1}, random(32)} {
				h.slowly = nil
				f.nonce(new(words), key, new(words), further)
				want, last := runtime.GOARCH == "amd64" && !intel && len(further) == 0, len(h.slowly)-1
				if slices.Contains(h.slowly[:last], !want) || h.slowly[last] || f.slowly {
					t.Error(intel, len(further), h.slowly, f.slowly)
				}
			}
		}
	})
}

// located notes the offsets of its frames.
type located struct {
	savedHash
	g    *generator
	seen []uintptr
}

func (h *located) Write(b []byte) (int, error) {
	var here byte
	h.seen = append(h.seen, (uintptr(unsafe.Pointer(&here))-uintptr(unsafe.Pointer(h.g)))&4095)
	return h.savedHash.Write(b)
}

// From any place on the stack the frames below nonce lie behind the generator and the state.
func TestOffsets(t *testing.T) {
	if runtime.GOARCH != "amd64" || standard || race {
		t.Skip("nothing is placed, or other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1)) // the stack stays where it is
	each(t, func(t *testing.T, c subject) {
		_, key, _ := c.keys()
		w := c.secret.work.New().(*work)
		if at := (reflect.ValueOf(w.h).Pointer() - uintptr(unsafe.Pointer(&w.generator))) & 4095; at < hashFrom || at+reflect.TypeOf(w.h).Elem().Size() > hashFrom+hashRoom {
			t.Error("the state lies at ", at)
		}
		var live []*work // which hold the places that fit, among free ones that do not
		for i := range 200 {
			if live = append(live, c.secret.work.New().(*work)); i%8 == 0 {
				runtime.GC()
			}
			if g := &live[i].generator; g.offset(reflect.ValueOf(g.h).Pointer())-hashFrom > hashRoom-224 {
				t.Fatal("no place for state ", i)
			}
		}
		h := &located{savedHash: w.h, g: &w.generator}
		w.h = h
		var down func(n int)
		down = func(n int) {
			if w.nonce(new(words), key, new(words), nil); n > 0 {
				down(n - 1)
			}
		}
		zeros()
		if down(512); slices.Min(h.seen) < hashFrom+hashRoom+512 {
			t.Error("a frame lies at ", slices.Min(h.seen))
		}
	})
}

// The search for a place goes on through collections, which would hand out the places passed again.
func TestPlaceWhileCollecting(t *testing.T) {
	if runtime.GOARCH != "amd64" || standard || race {
		t.Skip("nothing is placed")
	}
	runtime.GC()
	defer debug.SetGCPercent(debug.SetGCPercent(1))
	g, live := new(generator), []savedHash{}
	for i := range 600 {
		if g.placeHash(crypto.SHA512); g.offset(reflect.ValueOf(g.h).Pointer())-hashFrom > hashRoom-224 {
			t.Fatal("no place for state ", i)
		}
		if live = append(live, g.h); i%100 == 0 {
			runtime.GC()
		}
	}
	runtime.KeepAlive(live)
}

// sited is a field that notes where in a page its frames lie.
type sited struct {
	field
	seen *[]uintptr
}

func (f sited) mul(d, a, b vec) {
	var here byte
	*f.seen = append(*f.seen, uintptr(unsafe.Pointer(&here))%4096)
	f.field.mul(d, a, b)
}

// From any depth of the stack, the frames of a secret sum lie in the upper half of a page, if sums are placed.
func TestSumPlace(t *testing.T) {
	if runtime.GOARCH != "amd64" || standard || race || testing.CoverMode() != "" {
		t.Skip("nothing is placed, or other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1)) // the stack stays where it is
	defer func(was bool) { placeSums = was }(placeSums)
	inTurn(t, func(t *testing.T, c subject) {
		w, seen := c.secret.work.New().(*work), make([]uintptr, 0, 1<<15)
		w.field = sited{w.field, &seen}
		var down func(n int)
		down = func(n int) {
			before := len(seen)
			c.multiple(w, c.secret.base(), &c.half, nil, false)
			if seen = seen[:len(seen)-2]; len(seen) <= before { // the last two follow the sum
				t.Fatal("no products")
			}
			if n > 0 {
				down(n - 1)
			}
		}
		zeros()
		for _, placeSums = range []bool{true, false} {
			seen = seen[:0]
			if down(200); (slices.Min(seen) >= 2048) != placeSums {
				t.Error(placeSums, ": frames lie from ", slices.Min(seen), " to ", slices.Max(seen))
			}
		}
	})
}

// placed is a field that looks at what surrounds its calls in multiple.
type placed struct {
	field
	t     *testing.T
	w     *work
	signs *words
}

func (f placed) scan(x, y vec, t []uint64, digits []uint16) {
	if slices.ContainsFunc(digits, func(d uint16) bool { return d&mark == 0 }) {
		f.t.Error("a secret digit has no mark")
	}
	if *f.signs != (words{}) {
		f.t.Error("the signs are in memory while the tables are read")
	}
	f.field.scan(x, y, t, digits)
}

func (f placed) get(i int) words { f.w.spare = 1; return f.field.get(i) }

func (f placed) clear() {
	if f.w.spare != 0 && drains() {
		f.t.Error("no drain between the last result and the clearing")
	}
	f.field.clear()
}

func TestPlaces(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		w, u := c.secret.work.New().(*work), c.half
		w.field = placed{w.field, t, w, &u}
		sum(w, side{c.secret.base(), &u}, side{})
		c.multiple(w, c.secret.base(), &c.half, nil, false)
		c.multiple(w, c.secret.base(), &c.half, new(words), false)
	})
}
