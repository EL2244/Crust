//go:build linux && !goexperiment.runtimesecret

package fastp

import (
	"bytes"
	"crypto"
	"crypto/ecdsa"
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"reflect"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"testing"
	"unsafe"
)

// These calls go through erasing, and clear the registers after they have read a secret. TestRegisters counts others.
func TestErasedCalls(t *testing.T) {
	defer func(f func()) { clearRegisters = f }(clearRegisters)
	inTurn(t, func(t *testing.T, c subject) {
		key, private, _ := c.keys()
		calls := 0
		clearRegisters = func() { calls++ }
		for i, call := range []struct {
			f    func()
			want int
		}{
			{func() { k, _ := c.generateKey(); k.PublicKeyBytes() }, 3},
			{func() { _, _ = NewPrivateKey(key) }, 3},
			{func() { private.Equal(private) }, 1},
			{func() { private.Bytes() }, 1},
			{func() { private.makePoint() }, 2},
			{func() { _, _ = private.Sign(nil, random(32), crypto.SHA256) }, 1},
			{func() { _, _ = private.Sign(nil, random(c.hash.Size()), c.hash) }, 2},
		} {
			calls = 0
			if call.f(); calls != call.want {
				t.Errorf("call %d clears the registers %d times, not %d", i, calls, call.want)
			}
		}
	})
}

//go:noinline
func deep() byte {
	var b [wiped - 1024]byte
	retain(&b[0])
	return b[1]
}

// The stack has grown before f starts, and collections do not shrink it while f can be stopped, so it leaves no copy.
func TestStackStays(t *testing.T) {
	moved := make(chan bool)
	go erasing(func() {
		var here byte
		before := uintptr(unsafe.Pointer(&here))
		deep()
		runtime.GC()
		runtime.GC()
		moved <- before != uintptr(unsafe.Pointer(&here))
	})
	if <-moved {
		t.Error("the stack has moved")
	}
}

// copies counts the places in writable memory that hold b, which is one of them. Some kernels show the runtime's memory
// as [anon: Go: …], and on 386 a part of it can be [heap].
func copies(t *testing.T, b []byte) (n int) {
	maps, err := os.ReadFile("/proc/self/maps")
	if err != nil {
		t.Skip(err)
	}
	for line := range strings.Lines(string(maps)) {
		var from, to uintptr
		var mode string
		if _, _ = fmt.Sscanf(line, "%x-%x %s", &from, &to, &mode); mode == "rw-p" && (!strings.Contains(line, "[") || strings.Contains(line, "[anon") || strings.Contains(line, "[heap]")) {
			n += bytes.Count(unsafe.Slice((*byte)(unsafe.Add(unsafe.Pointer(&b[0]), from-uintptr(unsafe.Pointer(&b[0])))), to-from), b)
		}
	}
	return n
}

// A new key lies in memory once, in limbs. Sign and NewPrivateKey add no copy: they clear the bytes that pass between
// this package and crypto/ecdsa.
func TestHeapCopies(t *testing.T) {
	if race || runtime.GOARCH != "amd64" && runtime.GOARCH != "arm64" {
		t.Skip("other memory, or registers that are not cleared (README.md)")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	inTurn(t, func(t *testing.T, c subject) {
		fresh, signed, read, refusing := 100, 100, 100, *c.curve
		refusing.Curve = c.Params() // crypto/ecdsa takes no key on it
		for range 4 {               // a signal can save a further copy
			key, _ := c.generateKey()
			d := key.Bytes()
			fresh = min(fresh, copies(t, d[8:24])+copies(t, (*[24]byte)(unsafe.Pointer(key))[8:]))
			_, _ = key.Sign(nil, make([]byte, c.hash.Size()), c.hash)
			key.c = &refusing
			_, _ = key.Sign(nil, make([]byte, 32), crypto.SHA256)
			signed = min(signed, copies(t, d[8:24]))
			std, _ := ecdsa.ParseRawPrivateKey(c.Curve, d)
			word := slices.Clone(d[len(d)-24 : len(d)-8])
			slices.Reverse(word)
			before := copies(t, d[8:24]) + copies(t, word)
			_, _ = NewPrivateKey(std)
			read = min(read, copies(t, d[8:24])+copies(t, word)-before)
		}
		if fresh != 2 || signed != 1 || read > 0 { // d and the limbs, then d
			t.Errorf("copies of a key: %d when new, %d after Sign, %d more after NewPrivateKey", fresh, signed, read)
		}
	})
}

// The registers are cleared behind the copies of a key or a nonce, not before them.
func TestClearedBehind(t *testing.T) {
	if race {
		t.Skip("other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	defer func(f func()) { clearRegisters = f }(clearRegisters)
	inTurn(t, func(t *testing.T, c subject) {
		_, private, _ := c.keys()
		d, k, w, g := private.Bytes(), &PrivateKey{c: c.curve}, c.secret.work.New().(*work), c.secret.base()
		first := func(check func() bool, call func()) (ok bool) {
			calls := 0
			clearRegisters = func() {
				if calls++; calls == 1 {
					ok = check()
				}
			}
			call()
			return ok
		}
		if !first(func() bool { return k.x == private.x && k.d == limbs{} }, func() { k.set(d) }) {
			t.Error("set")
		}
		slices.Reverse(d)
		above := func() bool { // the frames of the callers hold the scalar
			var here byte
			return bytes.Contains(unsafe.Slice(&here, 1024), d[8:24])
		}
		if !first(above, func() { paint(); below(func() { private.times(w, g, nil) }) }) {
			t.Error("times")
		}
		h := &watched{savedHash: w.h, spare: new(uint64)}
		own, s := *c.curve, &shape{base: c.secret.base}
		s.work.New = func() any { w.h = h; return w }
		own.secret, private.c = s, &own
		if !first(func() bool { return len(h.drained) >= 39 }, func() { _, _ = private.SignRaw(d) }) { // the steps of nonce on P-384
			t.Error("sign")
		}
	})
}

// In the frame of modulus.mul zeros lie around the copy of x: before it the top word of the sum and 16 more, behind it 16.
func TestPaddedProduct(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	md, zeros := p521().n, make([]byte, 136)
	for range 4 { // a preemption can overwrite the frame, and the word below the top can be zero
		x := new(words).setBytes(random(65))
		left := residue(func() { below(func() { md.mul(x, x) }) })
		before, after, _ := bytes.Cut(left, append(zeros[:136:136], (*[72]byte)(unsafe.Pointer(x))[:]...))
		if bytes.HasPrefix(after, zeros[:128]) && !bytes.HasSuffix(before, zeros[:8]) {
			return
		}
	}
	t.Error("no 16 words of zeros before and behind")
}

// In end the number and its result have 16 words of zeros behind them, and there is no other copy but the result.
func TestPaddedEnd(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	md, zeros := newModulus(elliptic.P521().Params().N, big.NewInt(1)), make([]byte, 128)
	for range 4 { // a preemption can overwrite the frame
		s, z := new(division), new(words)
		setLane(&s.x, laneD, new(words).setBytes(random(65)))
		left := residue(func() { below(func() { *z = md.end(s) }) })
		padded := slices.Concat(zeros, (*[72]byte)(unsafe.Pointer(z))[:], zeros)
		if before, _, found := bytes.Cut(left, padded); found && !bytes.HasSuffix(before[:len(before)-8], zeros[:8]) {
			return
		}
	}
	t.Error("no 16 words of zeros before and behind")
}

// inverseInLanes ends so.
func TestPaddedInverse(t *testing.T) {
	if runtime.GOARCH == "amd64" && Implementation() != "ifma" {
		t.Skip("no IFMA")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	md, zeros := newModulus(elliptic.P521().Params().N, big.NewInt(1)), make([]byte, 128)
	md.useLanes()
	for range 4 {
		x, z := new(words).setBytes(random(65)), new(words)
		left := residue(func() { below(func() { *z = md.inverseInLanes(x, false) }) })
		if bytes.Contains(left, slices.Concat(zeros, (*[72]byte)(unsafe.Pointer(z))[:], zeros)) {
			return
		}
	}
	t.Error("no 16 words of zeros before and behind")
}

// On amd64 update reads copies of its operands in its own frame.
func TestUpdateOnCopies(t *testing.T) {
	if runtime.GOARCH != "amd64" || race {
		t.Skip("other code")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	md, in := p521().n, new([4]limbs)
	in[0].setWords(new(words).setBytes(random(65)))
	in[1].setWords(new(words).setBytes(random(65)))
	for range 4 { // a preemption can overwrite the frame
		in[2], in[3] = in[0], in[1]
		left := residue(func() { below(func() { md.update(&in[2], &in[3], matrix{1, 2, 3, 4}, md.inv) }) })
		has := func(l *limbs) bool { return bytes.Contains(left, (*[72]byte)(unsafe.Pointer(l))[:]) }
		if has(&in[0]) && has(&in[1]) && has(&md.limbs) && has(&in[2]) && has(&in[3]) {
			return
		}
	}
	t.Error("no copies in the frame")
}

// below calls f under the part of the stack that residue itself overwrites.
//
//go:noinline
func below(f func()) {
	var room [2048]byte
	retain(&room[0])
	f()
}

// The bytes drawn for a peer's scale do not stay on the stack in the form in which they were drawn.
func TestSeedCleared(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	inTurn(t, func(t *testing.T, _ subject) {
		drawn := random(32)
		drawing(t, drawn, func() {
			if bytes.Contains(residue(func() { below(func() { new(words).draw() }) }), drawn[8:24]) {
				t.Error("the drawn bytes stay on the stack")
			}
		})
	})
}

// scalar leaves no words on the stack.
func TestScalarCleared(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	inTurn(t, func(t *testing.T, c subject) {
		_, k, _ := c.keys()
		d := make([]byte, c.size)
		left := residue(func() { below(func() { k.scalar(d) }) })
		if slices.Reverse(d); bytes.Contains(left, d[8:24]) {
			t.Error("words of the scalar stay on the stack")
		}
	})
}

// On arm64 the portable inversion leaves its low limbs on the stack under the veil only. In the first pass that of f is
// known: the low limb of −n.
func TestVeiledSpills(t *testing.T) {
	if runtime.GOARCH != "arm64" || race {
		t.Skip("other code")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	md := newModulus(elliptic.P384().Params().N, big.NewInt(1))
	md.passes = 1
	x := words{binary.LittleEndian.Uint64(random(8)) >> 4}
	left := residue(func() { md.inverse(&x, false) })
	if bytes.Contains(left, binary.LittleEndian.AppendUint64(nil, uint64(md.negated[0]^veil))) {
		t.Error("a bare limb")
	}
}

// looking is a field that searches the frames of its callers when entries are read.
type looking struct {
	field
	find  []byte
	found *bool
}

func (f looking) scan(x, y vec, t []uint64, digits []uint16) {
	var here byte
	*f.found = *f.found || bytes.Contains(unsafe.Slice(&here, 3072), f.find)
	f.field.scan(x, y, t, digits)
}

// The words of a key leave the stack as soon as they have been used.
func TestKeyWordsCleared(t *testing.T) {
	if race || counted {
		t.Skip("other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	inTurn(t, func(t *testing.T, c subject) {
		_, k, _ := c.keys()
		w, g, room, found := c.secret.work.New().(*work), c.secret.base(), make([]byte, 2*c.size), false
		x, d, nonce := new(words), new(words), new(words).setBytes(random(c.size-1))
		half := new(c.n.mul(nonce, &c.half))
		escape = []*words{x.setLimbs(&k.x), d.setLimbs(&k.d), nonce, half}
		left := residue(func() { below(func() { _, _ = k.signWith(w, g, nonce, &c.rr, room) }) })
		for i := range c.size/8 - 1 {
			if bytes.Contains(left, (*[72]byte)(unsafe.Pointer(half))[8*i:][:8]) {
				t.Error("half of the nonce is left: word ", i)
			}
		}
		w.field = looking{w.field, (*[24]byte)(unsafe.Pointer(x))[8:], &found}
		residue(func() { below(func() { k.times(w, g, nil) }) })
		if found || bytes.Contains(left, (*[24]byte)(unsafe.Pointer(d))[8:]) {
			t.Error("in times: ", found, ", else in signWith")
		}
	})
}

var escape []*words

// drain zeroes the stack below its caller.
func TestDrainZeroesStack(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	var word uint64
	if left := residue(func() { below(func() { drain(&word) }) }); drains() && !race && !bytes.HasPrefix(left, make([]byte, 640)) {
		t.Error("no zeros below the caller")
	}
	word = 1
	if left := residue(func() { below(func() { drainSlowly(&word) }) }); drains() && !race && (!bytes.HasPrefix(left, make([]byte, 512)) || word != 0) {
		t.Error("no zeros from drainSlowly")
	}
}

// watching is a field that keeps the frames of its callers, up to top, as they are when entries are first read.
type watching struct {
	field
	top    *uintptr
	frames *[]uint64
}

func (f watching) scan(x, y vec, t []uint64, digits []uint16) {
	var here uint64
	if len(*f.frames) == 0 {
		*f.frames = append(*f.frames, unsafe.Slice(&here, (*f.top-uintptr(unsafe.Pointer(&here)))/8)...)
	}
	f.field.scan(x, y, t, digits)
}

// What the product of scalars spills is gone before multiple lays its frames there: at the first scan, only the words
// that signWith still needs follow the secret.
func TestWipedBeforeMultiple(t *testing.T) {
	if race || bits.UintSize != 64 {
		t.Skip("other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	inTurn(t, func(t *testing.T, c subject) {
		_, k, _ := c.keys()
		w, g, x, room := c.secret.work.New().(*work), c.secret.base(), new(words), make([]byte, 2*c.size)
		var top uintptr
		frames := make([]uint64, 0, 1024)
		w.field = watching{w.field, &top, &frames}
		for i, call := range []func(){
			func() { _, _ = k.signWith(w, g, x, &c.rr, room) },
			func() { k.times(w, g, nil) },
		} {
			least := 1024
			for range 4 { // a preemption can leave more
				var seen [2][]uint64
				for j := range seen {
					k.x.setWords(x.setBytes(random(c.size - 1)))
					frames = frames[:0]
					residue(func() { var mark uint64; top = uintptr(unsafe.Pointer(&mark)); call() })
					if seen[j] = slices.Clone(frames); len(frames) == 0 {
						t.Fatal("no scan")
					}
				}
				n := 0
				for j, a := range seen[0] {
					if a != seen[1][j] && a>>48 != 0 { // addresses and counts are smaller
						n++
					}
				}
				least = min(least, n)
			}
			if least > (1-i)*c.size/8+1 { // Go 1.26 spills one more
				t.Errorf("call %d: %d words", i, least)
			}
		}
	})
}

// On arm64 these functions have the wide frames of apart and farther.
func TestWideFrames(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("other frames")
	}
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	wide := func(t *testing.T, name string, bytes int, call func()) {
		if depth := len(residue(call)); depth < bytes {
			t.Error(name, ": ", depth, " bytes")
		}
	}
	f384, f521 := newField384(1), newField521(1)
	wide(t, "mul on P-384", 2048, func() { f384.mul(vec{}, vec{}, vec{}) })
	wide(t, "mul on P-521", 2048, func() { f521.mul(vec{}, vec{}, vec{}) })
	wide(t, "sqr on P-521", 2048, func() { f521.sqr(vec{}, vec{}) })
	inTurn(t, func(t *testing.T, c subject) {
		f := c.public.work.New().(*work).field
		wide(t, "inverse", 3072, func() { c.n.inverse(&words{}, true) })
		if c.name != "P-384/go" {
			wide(t, "get", 2048, func() { f.get(0) })
		}
		if c.name == "P-384/words" {
			wide(t, "pick", 2048, func() { f.pick(vec{}, vec{}, nil, nil) })
		}
	})
}

func TestFirstWord(t *testing.T) {
	for _, s := range []reflect.Type{reflect.TypeFor[PrivateKey](), reflect.TypeFor[Peer](), reflect.TypeFor[work](), reflect.TypeFor[generator]()} {
		if kind := s.Field(0).Type.Kind(); kind != reflect.Pointer && kind != reflect.Interface {
			t.Errorf("%v begins with %v", s, kind)
		}
	}
	if standard {
		return
	}
	for _, c := range subjects() {
		for _, s := range []*shape{c.secret, c.secretOnce} {
			w, k := s.work.New().(*work), wordsOf(new(big.Int).SetBytes(random(c.size-1)))
			p := &w.once
			if !s.once {
				p = s.base()
			} else if !c.seen(w, elliptic.Marshal(c.Curve, c.Params().Gx, c.Params().Gy), &k) {
				t.Fatal("G is refused")
			}
			x, _, _ := w.secretSum(p, &k)
			w.set(x.at, w.get(x.at))
			v := reflect.ValueOf(w.field)
			if v.Kind() != reflect.Pointer {
				continue
			}
			first := v.Elem()
			for first.Kind() == reflect.Struct || first.Kind() == reflect.Array {
				if first.Kind() == reflect.Struct {
					first = first.Field(0)
				} else {
					first = first.Index(0)
				}
			}
			if kind := first.Kind(); kind != reflect.Pointer && kind != reflect.Slice && !first.IsZero() {
				t.Errorf("%s: %v begins with %v", c.name, v.Type(), first)
			}
		}
	}
}
