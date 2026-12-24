package fastp

import (
	"bytes"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha512"
	"errors"
	"fmt"
	"hash"
	"reflect"
	"runtime"
	"slices"
	"testing"
	"unsafe"
)

// otherForm saves and loads the state of a hash function through save and load.
type otherForm struct {
	savedHash
	save, load func(b []byte) ([]byte, error)
}

func (h otherForm) AppendBinary(b []byte) ([]byte, error) {
	s, _ := h.savedHash.AppendBinary(nil)
	s, err := h.save(s)
	return append(b, s...), err
}

func (h otherForm) UnmarshalBinary(b []byte) error {
	s, err := h.load(bytes.Clone(b))
	return errors.Join(err, h.savedHash.UnmarshalBinary(s))
}

// Other forms of the saved state are noticed without a panic. testdata/modes.sh changes the form in crypto/sha512 itself.
func TestOtherStates(t *testing.T) {
	same := func(b []byte) ([]byte, error) { return b, nil }
	fails := func(b []byte) ([]byte, error) { return b, errors.New("no") }
	reversed := func(b []byte) ([]byte, error) { slices.Reverse(b); return b, nil }
	longer := func(b []byte) ([]byte, error) { return append(b, 0), nil }
	shorter := func(b []byte) ([]byte, error) { return b[:len(b)-1], nil }
	late := func(b []byte) ([]byte, error) { return append(b, make([]byte, b[len(b)-2]&(b[len(b)-1]>>7))...), nil } // longer after 384 bytes
	for _, h := range []func() hash.Hash{sha512.New384, sha512.New} {
		empty := func([]byte) ([]byte, error) { return h().(savedHash).AppendBinary(nil) }
		for i, form := range []otherForm{{nil, same, same}, {nil, fails, same}, {nil, same, fails}, {nil, reversed, reversed},
			{nil, longer, shorter}, {nil, same, empty}, {nil, late, same}} {
			if known := stateKnown(func() hash.Hash { form.savedHash = h().(savedHash); return form }); known != (i == 0) && (known || !standard) {
				t.Errorf("form %d: %v", i, known)
			}
		}
		if stateKnown(func() hash.Hash { return struct{ hash.Hash }{h()} }) {
			t.Error("a hash function that cannot save is taken")
		}
	}
}

// The nonce is that of RFC 6979 on crypto/hmac, and the generator's memory is cleared.
func TestNonce(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		_, key, _ := c.keys()
		w := c.secret.work.New().(*work)
		fresh := c.hash.New()
		if fresh.Size() != min(c.size, 64) {
			t.Error("not SHA-384 on P-384 and SHA-512 on P-521")
		}
		for n := range 33 {
			digest, further, h1 := make([]byte, c.hash.Size()), make([]byte, n), make([]byte, c.size)
			rand.Read(digest)
			rand.Read(further)
			e := c.digest(digest)
			e.fillBytes(h1)
			mac := func(k []byte, data ...[]byte) []byte {
				h := hmac.New(c.hash.New, k)
				h.Write(bytes.Join(data, nil))
				return h.Sum(nil)
			}
			k, v := make([]byte, len(digest)), bytes.Repeat([]byte{1}, len(digest))
			for b := range byte(2) {
				k = mac(k, v, []byte{b}, key.Bytes(), h1, further)
				v = mac(k, v)
			}
			var want words
			c.leftmost(&want, append(mac(k, v), mac(k, mac(k, v))...))
			var nonce words
			w.nonce(&nonce, key, &e, further)
			if nonce != want {
				t.Fatalf("nonce %x, want %x", nonce, want)
			}
			if !reflect.DeepEqual(w.generator, generator{h: w.h}) || fmt.Sprint(w.h) != fmt.Sprint(fresh) {
				t.Fatal("not cleared")
			}
		}
	})
}

// aligned is a hash function that looks where the key ends, in what is written and in the generator's data.
type aligned struct {
	savedHash
	g    *generator
	key  []byte
	ends []uintptr
}

func (h *aligned) Write(b []byte) (int, error) {
	for _, b := range [][]byte{b, h.g.data[:]} {
		if i := bytes.Index(b, h.key); i >= 0 {
			h.ends = append(h.ends, (uintptr(unsafe.Pointer(&b[i]))+uintptr(len(h.key)))%8)
		}
	}
	return h.savedHash.Write(b)
}

// The key ends with a word, or a byte before on arm64 and P-521 (curve.start).
func TestKeyPlace(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		_, key, _ := c.keys()
		w := c.secret.work.New().(*work)
		h := &aligned{savedHash: w.h, g: &w.generator, key: key.Bytes()}
		w.h = h
		w.nonce(new(words), key, new(words), random(32))
		want := uintptr(0)
		if runtime.GOARCH == "arm64" && c.bits == 521 {
			want = 7
		}
		if len(h.ends) < 4 || slices.Min(h.ends) != want || slices.Max(h.ends) != want {
			t.Error("the key ends at these places of words: ", h.ends)
		}
	})
}
