package fastp

import (
	"bytes"
	"crypto/cipher"
	"crypto/hmac"
	"crypto/rand"
	"io"
	"math/big"
	"reflect"
	"runtime"
	"slices"
	"testing"
)

// drawing runs f while rand.Reader gives these bytes, which f has to use up. Tests that call it are not parallel.
func drawing(t testing.TB, b []byte, f func()) {
	defer func(r io.Reader) { rand.Reader = r }(rand.Reader)
	r := bytes.NewReader(append(bytes.Clone(b), make([]byte, 1000)...))
	rand.Reader = r
	if f(); r.Len() != 1000 {
		t.Helper()
		t.Errorf("%d bytes drawn, not %d", len(b)+1000-r.Len(), len(b))
	}
}

func inTurn(t *testing.T, f func(t *testing.T, c subject)) {
	if standard {
		t.Skip("all is left to the standard library")
	}
	for _, c := range subjects() {
		t.Run(c.name, func(t *testing.T) { f(t, c) })
	}
}

func (c subject) sec1(x, y *big.Int) []byte { return slices.Concat([]byte{4}, c.bytes(x), c.bytes(y)) }

func (c subject) bytes(x *big.Int) []byte { return x.FillBytes(make([]byte, c.size)) }

// signature is RFC 6979, with the further bytes of section 3.6, on crypto/hmac, crypto/ecdh and math/big.
func (c subject) signature(d, digest, further []byte) []byte {
	n := c.Params().N
	bits2int := func(b []byte) *big.Int {
		return new(big.Int).Rsh(new(big.Int).SetBytes(b), uint(max(8*len(b)-c.bits, 0)))
	}
	mac := func(k []byte, data ...[]byte) []byte {
		h := hmac.New(c.hash.New, k)
		h.Write(bytes.Join(data, nil))
		return h.Sum(nil)
	}
	e := bits2int(digest)
	e.Mod(e, n)
	k, v := make([]byte, c.hash.Size()), bytes.Repeat([]byte{1}, c.hash.Size())
	for b := range byte(2) {
		k = mac(k, v, []byte{b}, d, c.bytes(e), further)
		v = mac(k, v)
	}
	var t []byte
	for 8*len(t) < c.bits {
		v = mac(k, v)
		t = append(t, v...)
	}
	return c.signatureWith(d, e, bits2int(t))
}

// signatureWith returns nil if the nonce is out of range.
func (c subject) signatureWith(d []byte, e, nonce *big.Int) []byte {
	point, err := c.ecdh.NewPrivateKey(c.bytes(nonce))
	if err != nil {
		return nil
	}
	n, r := c.Params().N, new(big.Int).SetBytes(point.PublicKey().Bytes()[1:1+c.size])
	s := new(big.Int).Mul(r.Mod(r, n), new(big.Int).SetBytes(d))
	s.Add(s, e).Mul(s, new(big.Int).ModInverse(nonce, n))
	return c.fixed(r, s.Mod(s, n))
}

// Signatures are the ones that key, digest and 32 drawn bytes fix, each bit of the nonce included.
func TestHedgedSignatures(t *testing.T) {
	inTurn(t, func(t *testing.T, c subject) {
		key, private, _ := c.keys()
		digest := random(c.hash.Size())
		if der, _ := key.Sign(nil, digest, c.hash); !bytes.Equal(raw(c.size, der), c.signature(private.Bytes(), digest, nil)) {
			t.Fatal("the reference is wrong")
		}
		for n := 1; n < 200; n += 3 {
			digest, further := random(n), random(32)
			want := c.signature(private.Bytes(), digest, further)
			drawing(t, append(further, further...), func() {
				rs, _ := private.SignRaw(digest)
				if der, _ := private.Sign(rand.Reader, digest, nil); !bytes.Equal(rs, want) || !bytes.Equal(raw(c.size, der), want) {
					t.Errorf("key %x, digest %x, drawn %x", private.Bytes(), digest, further)
				}
			})
		}
	})
}

// forced is a hash function whose values are, two calls at a time, the first and the second part of t.
type forced struct {
	savedHash
	t     []byte
	calls int
}

func (h *forced) AppendBinary(b []byte) ([]byte, error) {
	b, err := h.savedHash.AppendBinary(b)
	copy(b[4:], h.t[h.calls/2%2*h.Size():][:h.Size()])
	h.calls++
	return b, err
}

// Signing fails if the hash function gives a nonce outside [1, n − 1].
func TestNonceRange(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		_, private, _ := c.keys()
		digest, n, top := random(c.hash.Size()), c.Params().N, new(big.Int).Lsh(big.NewInt(1), uint(c.bits))
		e := c.digest(digest)
		for _, centre := range []*big.Int{big.NewInt(1), n, top.Sub(top, big.NewInt(2))} {
			for i := int64(-1); i <= 1; i++ {
				nonce := new(big.Int).Add(centre, big.NewInt(i))
				h := &forced{savedHash: newHash(c.hash), t: new(big.Int).Lsh(nonce, uint(16*c.hash.Size()-c.bits)).FillBytes(make([]byte, 2*c.hash.Size()))}
				own, s := *c.curve, &shape{base: c.secret.base}
				s.work.New = func() any { w := c.secret.work.New().(*work); w.h = h; return w }
				own.secret, private.c = s, &own
				want := c.signatureWith(private.Bytes(), e.big(), nonce)
				if got, err := private.SignRaw(digest); !bytes.Equal(got, want) || (err == nil) != (want != nil) {
					t.Errorf("nonce %x: %x, %v", nonce, got, err)
				}
			}
		}
	})
}

// A key is the first draw in [1, n − 1], cut to the bits of n.
func TestKeyDraws(t *testing.T) {
	inTurn(t, func(t *testing.T, c subject) {
		n := c.Params().N
		excess := c.bytes(new(big.Int))
		excess[0] = byte(0xff << (c.bits - 8*c.size + 8))
		refused := bytes.Join([][]byte{excess, c.bytes(n), c.bytes(new(big.Int).Add(n, big.NewInt(1))), bytes.Repeat([]byte{0xff}, c.size)}, nil)
		for i, d := range []*big.Int{big.NewInt(1), new(big.Int).Sub(n, big.NewInt(1)), new(big.Int).Rsh(n, 1), new(big.Int).Rsh(n, 2), new(big.Int).Rsh(n, 9)} {
			drawn := c.bytes(d)
			drawn[0] |= excess[0]
			drawing(t, append(refused[:i*c.size:i*c.size], drawn...), func() {
				if k, err := c.generateKey(); err != nil || !bytes.Equal(k.Bytes(), c.bytes(d)) {
					t.Errorf("draw %d: %v", i, err)
				}
			})
		}
	})
}

// The entries of a peer's tables are at the scale 2^256 plus 32 drawn bytes.
func TestPeerFactor(t *testing.T) {
	inTurn(t, func(t *testing.T, c subject) {
		key, _ := c.ecdh.GenerateKey(rand.Reader)
		drawn := random(32)
		factor := new(big.Int).SetBytes(append([]byte{1}, drawn...))
		// over says whether the powers are those of bare times the factor to the e.
		over := func(powers, bare []words, e int64) bool {
			for i := range powers {
				want := new(big.Int).Exp(factor, big.NewInt(int64(2+i)*e), c.Params().P)
				if powers[i] != wordsOf(want.Mod(want.Mul(want, bare[i].big()), c.Params().P)) {
					return false
				}
			}
			return true
		}
		drawing(t, drawn, func() {
			if !over(headOf(c.newPeer(key.PublicKey(), c.secret).comb), []words{{1}, {1}}, 1) {
				t.Error("kept")
			}
		})
		// ECDH draws it too. The differences of 3, 4 and 16 pairs, which join the denominator, are over it as well.
		_, private, _ := c.keys()
		w, use := c.secretOnce.work.New().(*work), &noting{}
		c.seen(w, key.PublicKey().Bytes(), &words{1})
		bare := []words{w.get(head.at + 2), w.get(head.at + 3)}
		use.field, w.field = w.field, use
		own, s := *c.curve, &shape{columns: c.secretOnce.columns, teeth: 6, count: 1, started: c.secretOnce.started, secret: true, once: true}
		s.work.New = func() any { return w }
		own.secretOnce, private.c = s, &own
		drawing(t, drawn, func() {
			if _, err := private.ECDH(key.PublicKey()); err != nil || !over(use.head[2:], bare, 7*9*33) {
				t.Error("seen once")
			}
		})
	})
}

// noting is a field that keeps the head as it is when the entries are read.
type noting struct {
	field
	head [4]words
}

func (f *noting) scan(x, y vec, t []uint64, digits []uint16) {
	for i := range f.head {
		f.head[i] = f.get(head.at + i)
	}
	f.field.scan(x, y, t, digits)
}

// headOf returns the powers of the denominator of a kept comb.
func headOf(cb *comb) []words {
	w := cb.work.New().(*work)
	w.begin(cb)
	return []words{w.get(head.at + 2), w.get(head.at + 3)}
}

type readerFunc func([]byte) (int, error)

func (f readerFunc) Read(b []byte) (int, error) { return f(b) }

// A new key is drawn on the thread whose signal stack is cleared afterwards, and the thread is released. A replaced
// reader runs without the lock, and a caller keeps its own.
func TestDrawnOnOneThread(t *testing.T) {
	locked := lockedToThread
	if !systemReader() {
		t.Error("the system's reader is taken for another")
	}
	was := rand.Reader
	if rand.Reader = (cipher.StreamReader{}); systemReader() {
		t.Error("another reader of the standard library is taken for the system's")
	}
	rand.Reader = was
	inTurn(t, func(t *testing.T, c subject) {
		defer func(r io.Reader, path string) { rand.Reader, system = r, path }(rand.Reader, system)
		within := false
		rand.Reader = readerFunc(func(b []byte) (int, error) { within = locked(); return bytes.NewReader(c.bytes(big.NewInt(1))).Read(b) })
		if _, err := c.generateKey(); err != nil || within || locked() {
			t.Error("replaced: ", err, within, locked())
		}
		runtime.LockOSThread()
		_, _ = c.generateKey()
		if kept := locked(); !kept {
			t.Error("the caller's lock is gone")
		}
		runtime.UnlockOSThread()
		system = reflect.TypeOf(rand.Reader).PkgPath()
		defer AroundSecrets(nil)
		AroundSecrets(func(begin bool) { within = within && (!begin || locked()) }) // still at the pin
		if _, err := c.generateKey(); err != nil || !within || locked() {
			t.Error("system: ", err, within, locked())
		}
	})
}
