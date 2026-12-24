package fastp

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/fips140"
	"crypto/rand"
	"encoding/asn1"
	"math/big"
	mathrand "math/rand/v2"
	"runtime"
	"runtime/debug"
	"runtime/pprof"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unsafe"
)

// A subject is a curve with one of the configs that this processor runs.
type subject struct {
	*curve
	name string
}

var subjects = sync.OnceValue(func() (all []subject) {
	for i := range configs384 {
		all = append(all, subject{newCurve(elliptic.P384(), ecdh.P384(), crypto.SHA384, configs384[:i+1]), "P-384/" + configs384[i].name})
	}
	for i := range configs521 {
		all = append(all, subject{newCurve(elliptic.P521(), ecdh.P521(), crypto.SHA512, configs521[:i+1]), "P-521/" + configs521[i].name})
	}
	all[len(configs384)-1].curve, all[len(all)-1].curve = p384(), p521() // those of the exported functions
	return all
})

func (c subject) shipped() bool { return c.curve == p384() || c.curve == p521() }

func each(t *testing.T, f func(t *testing.T, c subject)) {
	if standard {
		t.Skip("all is left to the standard library")
	}
	for _, c := range subjects() {
		t.Run(c.name, func(t *testing.T) { t.Parallel(); f(t, c) })
	}
}

// seeded returns a generator whose seed shows if the test fails.
func seeded(t testing.TB) *mathrand.Rand {
	seed := mathrand.Uint64()
	t.Log("seed ", seed)
	return mathrand.New(mathrand.NewPCG(seed, 0))
}

func (c subject) keys() (*ecdsa.PrivateKey, *PrivateKey, *PublicKey) {
	key, _ := ecdsa.GenerateKey(c.Curve, rand.Reader)
	d, _ := key.Bytes()
	private, _ := c.parsePrivateKey(d)
	public, _ := c.newPublicKey(&key.PublicKey, c.public)
	return key, private, public
}

func random(n int) []byte {
	b := make([]byte, n)
	rand.Read(b)
	return b
}

func (c subject) fixed(r, s *big.Int) []byte {
	return append(r.FillBytes(make([]byte, c.size)), s.FillBytes(make([]byte, c.size))...)
}

func TestAgainstCryptoECDSA(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		for range 100 {
			digest := random(c.hash.Size())
			der, _ := key.Sign(nil, digest, c.hash) // by RFC 6979
			var rs struct{ R, S *big.Int }
			_, _ = asn1.Unmarshal(der, &rs)
			want := c.fixed(rs.R, rs.S)
			if got, err := private.Sign(nil, digest, c.hash); !bytes.Equal(got, der) {
				t.Fatalf("got %x, %v, want %x", got, err, der)
			}
			hedged, err := private.SignRaw(digest)
			if again, _ := private.SignRaw(digest); err != nil || bytes.Equal(hedged, again) || !public.standardVerify(digest, hedged) {
				t.Fatalf("hedged: %x, %v", hedged, err)
			}
			if !once.VerifyRaw(digest, want) || !public.VerifyRaw(digest, want) || !public.VerifyRaw(digest, hedged) {
				t.Fatal("a signature is refused")
			}
			if digest[3]++; public.VerifyRaw(digest, want) || once.VerifyRaw(digest, want) {
				t.Fatal("a signature of another digest is taken")
			}
		}
	})
}

func TestAgainstCryptoECDH(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		bits := new(big.Int)
		for range 50 {
			private, _ := c.generateKey()
			bits.Or(bits, new(big.Int).SetBytes(private.Bytes()))
			ours, _ := c.ecdh.NewPrivateKey(private.Bytes())
			theirs, _ := c.ecdh.GenerateKey(rand.Reader)
			want, _ := ours.ECDH(theirs.PublicKey())
			once, _ := private.ECDH(theirs.PublicKey())
			kept, _ := private.ECDHWith(c.newPeer(theirs.PublicKey(), c.secret))
			public, _ := private.PublicKey().ECDH()
			if !public.Equal(ours.PublicKey()) || !bytes.Equal(once, want) || !bytes.Equal(kept, want) {
				t.Fatalf("key %x, peer %x", private.Bytes(), theirs.PublicKey().Bytes())
			}
		}
		if bits.Add(bits, big.NewInt(1)).TrailingZeroBits() != uint(c.bits) {
			t.Error("keys lack some bit")
		}
	})
}

func TestStandard(t *testing.T) {
	if standard != (boring || fips140.Enabled()) {
		t.Error("all is left to the standard library: this Go saves the state of SHA-512 in a form that nonce.go does not know")
	}
}

// TestInterface goes through the exported functions, also as they run in FIPS mode.
func TestInterface(t *testing.T) {
	defer func(was bool) { standard = was }(standard)
	for _, standard = range []bool{standard, true} {
		if (Implementation() == "standard") != standard {
			t.Error("Implementation is ", Implementation())
		}
		for _, c := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
			a, _ := GenerateKey(c)
			b, _ := GenerateKey(c)
			again, _ := ParsePrivateKey(c, a.Bytes())
			std, _ := ecdsa.ParseRawPrivateKey(c, a.Bytes())
			copied, _ := NewPrivateKey(std)
			if after, _ := std.Bytes(); !bytes.Equal(after, a.Bytes()) {
				t.Fatal("NewPrivateKey has changed its argument")
			}
			if !std.PublicKey.Equal(a.Public()) || !again.PublicKey().Equal(copied.Public()) || a.PublicKey().Equal(b.Public()) {
				t.Fatal("keys")
			}
			public, _ := NewPublicKey(&std.PublicKey)
			digest := random(32)
			der, _ := crypto.Signer(a).Sign(rand.Reader, digest, crypto.SHA256)
			rs, _ := copied.SignRaw(digest)
			if !ecdsa.VerifyASN1(&std.PublicKey, digest, der) || !VerifyASN1(&std.PublicKey, digest, der) || !public.VerifyASN1(digest, der) ||
				!VerifyRaw(&std.PublicKey, digest, rs) || !public.VerifyRaw(digest, rs) || VerifyRaw(b.PublicKey(), digest, rs) {
				t.Fatal("signatures")
			}
			pa, _ := a.PublicKey().ECDH()
			pb, _ := b.PublicKey().ECDH()
			peer, _ := NewPeer(pa)
			x, _ := a.ECDH(pb)
			if y, err := b.ECDHWith(peer); err != nil || !bytes.Equal(x, y) || len(x) != len(rs)/2 {
				t.Fatal("secrets")
			}
		}
	}
}

func FuzzVerify(f *testing.F) {
	if standard {
		f.Skip()
	}
	var keys []*PublicKey
	for _, c := range subjects() {
		key, _ := ecdsa.ParseRawPrivateKey(c.Curve, append(make([]byte, c.size-1), 5))
		private, _ := c.parsePrivateKey(append(make([]byte, c.size-1), 5))
		public, _ := c.newPublicKey(&key.PublicKey, c.public)
		digest := make([]byte, c.hash.Size())
		rs, _ := private.sign(digest, 0)
		f.Add(digest, rs)
		keys = append(keys, public)
	}
	f.Fuzz(func(t *testing.T, digest, rs []byte) {
		for _, k := range keys {
			if want := len(digest) > 0 && len(rs) == 2*k.c.size && k.standardVerify(digest, rs); k.VerifyRaw(digest, rs) != want {
				t.Errorf("want %v", want)
			}
		}
	})
}

func FuzzASN1(f *testing.F) {
	key, _ := ecdsa.ParseRawPrivateKey(elliptic.P384(), append(make([]byte, 47), 5))
	der, _ := key.Sign(nil, make([]byte, 48), crypto.SHA384)
	inner := append([]byte{0x30, der[1] + 2}, append(der[2:len(der):len(der)], 5, 0)...)
	for _, seed := range [][]byte{der, append(der[:len(der):len(der)], 0), inner, append([]byte{0x30, 0x81}, der[1:]...), {0x30, 6, 2, 1, 0xff, 2, 1, 1}} {
		f.Add(seed)
	}
	f.Fuzz(func(t *testing.T, der []byte) {
		if VerifyASN1(&key.PublicKey, make([]byte, 48), der) != ecdsa.VerifyASN1(&key.PublicKey, make([]byte, 48), der) {
			t.Error("the verdicts differ")
		}
	})
}

func TestRefusals(t *testing.T) {
	p256, _ := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	_, err := ParsePrivateKey(elliptic.P256(), random(32))
	if _, err2 := NewPrivateKey(p256); err == nil || err2 == nil {
		t.Error("private key on P-256")
	}
	if der, _ := ecdsa.SignASN1(rand.Reader, p256, []byte{1}); !VerifyASN1(&p256.PublicKey, []byte{1}, der) {
		t.Error("P-256 is not passed on")
	}
	if _, err := NewPublicKey(&p256.PublicKey); err == nil {
		t.Error("public key on P-256")
	}
	peer, _ := p256.PublicKey.ECDH()
	if _, err := NewPeer(peer); err == nil || VerifyRaw(&p256.PublicKey, random(32), random(64)) {
		t.Error("peer or signature on P-256")
	}
	if _, err := GenerateKey(elliptic.P256()); err == nil {
		t.Error("new key on P-256")
	}
	each(t, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		_, err := private.ECDH(peer)
		if _, err2 := private.ECDHWith(&Peer{c: map[int]*curve{384: p521(), 521: p384()}[c.bits], q: private.PublicKeyBytes(), comb: c.secret.base()}); err == nil || err2 == nil {
			t.Error("peer on another curve")
		}
		for _, d := range [][]byte{nil, make([]byte, c.size), c.Params().N.Bytes(), private.Bytes()[1:], random(100)} {
			if _, err := ParsePrivateKey(c.Curve, d); err == nil {
				t.Errorf("private key %x", d)
			}
		}
		if _, err := NewPublicKey(&ecdsa.PublicKey{Curve: c.Curve, X: key.X, Y: key.X}); err == nil {
			t.Error("point off the curve")
		}
		for _, d := range []*big.Int{new(big.Int), new(big.Int).Neg(key.D), c.Params().N, new(big.Int).SetBit(key.D, 8*c.size, 1)} {
			if _, err := NewPrivateKey(&ecdsa.PrivateKey{PublicKey: key.PublicKey, D: d}); err == nil {
				t.Errorf("private key %x", d)
			}
		}
		top := new(big.Int).Sub(c.Params().N, big.NewInt(1))
		if k, err := NewPrivateKey(&ecdsa.PrivateKey{PublicKey: key.PublicKey, D: top}); err != nil || !bytes.Equal(k.Bytes(), top.Bytes()) {
			t.Error("private key n − 1")
		}
		for _, h := range []crypto.Hash{crypto.SHA256, crypto.SHA384, crypto.SHA512, crypto.SHA3_384, crypto.SHA3_512} {
			got, _ := private.Sign(nil, make([]byte, h.Size()), h)
			if want, err := key.Sign(nil, make([]byte, h.Size()), h); err != nil || !bytes.Equal(got, want) {
				t.Error("no deterministic signature with", h)
			}
		}
		if _, err := private.Sign(nil, random(c.hash.Size()), nil); err == nil {
			t.Error("neither randomness nor a hash function")
		}
		if _, err := private.Sign(rand.Reader, random(c.hash.Size()), crypto.Hash(0)); err == nil {
			t.Error("no hash function")
		}
		if _, other, _ := c.keys(); !private.Equal(private) || private.Equal(other) || private.Equal(key) {
			t.Error("Equal")
		}
		if _, err := private.Sign(rand.Reader, random(32), c.hash); err == nil {
			t.Error("digest of 32 bytes")
		}
		if _, err := private.SignRaw(nil); err == nil {
			t.Error("empty digest")
		}
		digest := random(c.hash.Size())
		rs, _ := private.SignRaw(digest)
		if public.VerifyRaw(nil, rs) || public.VerifyRaw(digest, rs[1:]) || public.VerifyRaw(digest, append(rs, 0)) {
			t.Error("wrong lengths")
		}
		// The key as its own nonce gives r = x(Q), and s = 0 for e = −r·d.
		d, w := new(words).setLimbs(&private.x), c.secret.work.New().(*work)
		e := new(big.Int).SetBytes(private.makePoint()[1 : 1+c.size])
		zeroing := wordsOf(e.Mod(e.Neg(e.Mul(e, d.big())), c.Params().N))
		_, err = private.signWith(w, c.secret.base(), d, &zeroing, rs)
		if _, err2 := private.signWith(w, c.secret.base(), &c.n.m, d, rs); err == nil || err2 == nil {
			t.Error("s = 0, or the nonce n")
		}
	})
}

// A zero denominator gives an error: the scalar 0 meets one.
func TestZeroDenominator(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		key, private, _ := c.keys()
		peer, _ := key.PublicKey.ECDH()
		private.x.setWords(new(words))
		if _, err := private.ECDH(peer); err == nil {
			t.Error("no error")
		}
		if !panics(func() { private.PublicKeyBytes() }) {
			t.Error("a public key for 0")
		}
		own, void := *c.curve, c.newComb(c.secret, peer.Bytes(), new(words)) // at the scale 0
		own.secret = &shape{base: func() *comb { return void }}
		if _, err := own.generateKey(); err == nil {
			t.Error("a new key without a public key")
		}
		broken := &PrivateKey{c: c.curve, q: c.sec1(key.X, key.X)}
		if broken.made[0].Do(func() {}); !panics(func() { broken.PublicKey() }) {
			t.Error("a public key off the curve")
		}
	})
}

// Goroutines that wait inside a call, for tables or for a replaced rand.Reader, do not hold a thread each.
func TestThreads(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	c := newCurve(elliptic.P521(), ecdh.P521(), crypto.SHA512, configs521) // with no tables yet
	key, _ := c.parsePrivateKey(append(make([]byte, 65), 1))
	before := pprof.Lookup("threadcreate").Count()
	var all sync.WaitGroup
	for range 1000 {
		all.Go(func() { _, _ = key.SignRaw([]byte{1}) })
	}
	all.Wait()
	system, one := rand.Reader, sync.Mutex{}
	defer func() { rand.Reader = system }()
	rand.Reader = readerFunc(func(b []byte) (int, error) {
		one.Lock()
		defer one.Unlock()
		time.Sleep(10 * time.Microsecond)
		return system.Read(b)
	})
	for range 300 {
		all.Go(func() { _, _ = c.generateKey() })
	}
	all.Wait()
	if n := pprof.Lookup("threadcreate").Count() - before; n > runtime.GOMAXPROCS(0)+50 {
		t.Error(n, " threads")
	}
}

// busy returns calls with secrets, and how a dump would show words of a key, a nonce and a shared secret among them.
//
//go:noinline
func (c subject) busy() (calls []func(), shown []string) {
	key, other, _ := c.keys()
	private, _ := c.generateKey()
	dh, _ := key.PublicKey.ECDH()
	peer, digest := c.newPeer(dh, c.secret), random(c.hash.Size())
	shared, _ := private.ECDHWith(peer)
	e, all := c.digest(digest), [7]words{}
	all[0].setLimbs(&private.d)
	all[1].setLimbs(&private.x)
	for i := range private.x {
		all[5][i], all[6][i] = uint64(private.x[i]), uint64(private.d[i])
	}
	all[2].setBytes(shared)
	c.secret.work.New().(*work).nonce(&all[3], private, &e, nil)
	all[4] = c.n.mul(&all[3], &c.half)
	for i := range 6 * len(all) {
		shown = append(shown, "0x"+strconv.FormatUint(all[i/6][i%6], 16))
	}
	d := other.Bytes()
	return []func(){
		func() { _, _ = private.sign(digest, 0) },
		func() { _, _ = private.SignRaw(digest) },
		func() { _, _ = private.ECDHWith(peer) },
		func() { _, _ = private.ECDH(dh) },
		func() { private.makePoint() },
		func() { clear(private.Bytes()) },
		func() { _, _ = c.parsePrivateKey(d) },
		func() { _, _ = c.generateKey() },
	}, shown
}

//go:noinline
func zeros() byte {
	var b [1 << 16]byte
	return b[len(configs384)]
}

// Dumps of all goroutines show no word of a secret, and none of the functions that work on secrets.
func TestDumps(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	var calls []func()
	banned := []string{").nonce(", ").derive(", ").signWith(", ").times(", ").scalar("}
	gc := debug.SetGCPercent(-1) // the stack stays where it is, and leaves no copy that another goroutine could get
	zeros()
	for _, c := range subjects() {
		f, shown := c.busy()
		calls, banned = append(calls, f...), append(banned, shown...)
	}
	zeros()
	debug.SetGCPercent(gc)
	var stop atomic.Bool
	var all sync.WaitGroup
	defer all.Wait()
	defer stop.Store(true)
	for _, f := range calls {
		all.Go(func() {
			for !stop.Load() {
				f()
			}
		})
	}
	text := make([]byte, 1<<20)
	for start := time.Now(); time.Since(start) < time.Second; {
		dump := text[:runtime.Stack(text, true)]
		for _, s := range banned {
			if at := bytes.Index(dump, []byte(s)); at >= 0 {
				t.Fatalf("a dump shows %s:\n%s", s, dump[max(at-200, 0):min(at+800, len(dump))])
			}
		}
	}
}

// math/big runs outside the pin.
func TestReadBeforePin(t *testing.T) {
	defer AroundSecrets(nil)
	inTurn(t, func(t *testing.T, c subject) {
		key, private, _ := c.keys()
		AroundSecrets(func(bool) { key.D.SetInt64(1) })
		if got, err := NewPrivateKey(key); err != nil || !bytes.Equal(got.Bytes(), private.Bytes()) {
			t.Error("the scalar was read within the pin: ", err)
		}
		AroundSecrets(nil)
	})
}

// The function of AroundSecrets runs before and after each piece of work on secrets, and cannot be stopped.
func TestAroundSecrets(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	defer AroundSecrets(nil)
	var calls string
	AroundSecrets(func(begin bool) { calls += map[bool]string{true: "(", false: ")"}[begin] })
	if secretly(func() { calls += "a" }, func() { calls += "b" }); calls != "a(b)" {
		t.Errorf("calls in the order %s", calls)
	}
	calls = ""
	if secretly(func() {}, func() { AroundSecrets(nil) }); calls != "()" {
		t.Errorf("the function that saw the beginning has seen %s", calls)
	}
	AroundSecrets(func(begin bool) { calls += map[bool]string{true: "(", false: ")"}[begin] })
	for _, c := range subjects() {
		f, _ := c.busy()
		for i := range f {
			calls = ""
			if f[i](); calls == "" || strings.ReplaceAll(calls, "()", "") != "" {
				t.Errorf("call %d: %q", i, calls)
			}
		}
	}
	for _, at := range []bool{true, false} {
		var state atomic.Int32 // 1: f runs, 2: the world was stopped
		var other sync.WaitGroup
		other.Go(func() {
			for state.Load() == 0 {
				runtime.Gosched()
			}
			runtime.ReadMemStats(new(runtime.MemStats))
			state.Store(2)
		})
		stopped := false
		AroundSecrets(func(begin bool) {
			if begin == at {
				state.Store(1)
				for start := time.Now(); time.Since(start) < 50*time.Millisecond; {
				}
				stopped = state.Load() == 2
			}
		})
		secretly(func() {}, func() {})
		if other.Wait(); stopped {
			t.Errorf("stopped in f(%v)", at)
		}
	}
}

// No word of a key at rest that follows its scalar has the form of an address of up to 57 bits.
func TestAtRest(t *testing.T) {
	if unsafe.Sizeof(uintptr(0)) != 8 {
		t.Skip("shorter addresses")
	}
	each(t, func(t *testing.T, c subject) {
		first, _ := c.generateKey()
		for range 1000 {
			k, _ := c.generateKey()
			k.q = first.q
			a, b := (*[unsafe.Sizeof(*k) / 8]int64)(unsafe.Pointer(first)), (*[unsafe.Sizeof(*k) / 8]int64)(unsafe.Pointer(k))
			for i, w := range b {
				if w != a[i] && (w>>56 == 0 || w>>56 == -1) {
					t.Fatalf("word %d is %x", i, w)
				}
			}
		}
	})
}

// A nil key gives a panic that can be recovered.
func TestNilKey(t *testing.T) {
	_, private, _ := subjects()[0].keys()
	var none *PrivateKey
	for _, f := range []func(){func() { none.Bytes() }, func() { private.Equal(none) }, func() { _, _ = none.SignRaw([]byte{1}) }} {
		func() {
			defer func() { _ = recover() }()
			f()
			t.Error("no panic")
		}()
	}
}

// TestConcurrentUse shares keys and pools among goroutines, which collections stop, preempt and move.
func TestConcurrentUse(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		peer, _ := key.PublicKey.ECDH()
		want, _ := private.ECDH(peer)
		var all sync.WaitGroup
		for i := range 8 {
			all.Go(func() {
				for range 50 {
					digest := random(c.hash.Size())
					rs, _ := private.SignRaw(digest)
					if got, _ := private.ECDH(peer); !public.VerifyRaw(digest, rs) || !bytes.Equal(got, want) {
						t.Error("wrong results")
					}
					if i == 0 {
						runtime.GC()
					}
				}
			})
		}
		all.Wait()
	})
}

// TestEdges signs and verifies with keys, nonces and digests whose words are often all zeros or all ones.
func TestEdges(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		r, n := seeded(t), c.Params().N
		for range 150 {
			d, k, digest := edgy(r, n), edgy(r, n), edgy(r, new(big.Int).Lsh(n, 300)).Bytes()
			key, err := ecdsa.ParseRawPrivateKey(c.Curve, d.FillBytes(make([]byte, c.size)))
			if err != nil || len(digest) == 0 {
				continue
			}
			private, _ := c.parsePrivateKey(d.FillBytes(make([]byte, c.size)))
			nonce, e := wordsOf(k), c.digest(digest)
			rs, err := private.signWith(c.secret.work.New().(*work), c.secret.base(), &nonce, &e, make([]byte, 2*c.size))
			public, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
			if (err == nil) != (k.Sign() > 0) || err == nil && !(public.standardVerify(digest, rs) && public.VerifyRaw(digest, rs)) {
				t.Fatalf("key %x, nonce %x, digest %x: %x, %v", d, k, digest, rs, err)
			}
			rs = c.fixed(edgy(r, c.Params().P), edgy(r, c.Params().P))
			if public.VerifyRaw(digest, rs) != public.standardVerify(digest, rs) {
				t.Fatalf("key %x, digest %x, signature %x", d, digest, rs)
			}
		}
	})
}

var race bool

func TestAllocations(t *testing.T) {
	if standard || race {
		t.Skip("other code, or the race detector, which empties pools")
	}
	for _, c := range subjects() {
		key, private, public := c.keys()
		digest := random(c.hash.Size())
		signature, _ := private.SignRaw(digest)
		dh, _ := key.PublicKey.ECDH()
		peer := c.newPeer(dh, c.secret)
		if n := testing.AllocsPerRun(50, func() { _, _ = private.ECDHWith(peer) }); n > 1 {
			t.Errorf("%s: %v allocations in ECDH", c.name, n)
		}
		room := make([]byte, c.size)
		for i, call := range []func(){ // secretly wants one
			func() { private.Equal(private) }, func() { private.Bytes() }, func() { private.makePoint() },
			func() { _, _ = private.SignRaw(digest) }, func() { _, _ = private.ECDHWith(peer) }, func() { _, _ = c.parsePrivateKey(room) },
		} {
			if testing.AllocsPerRun(20, call) < 1 {
				t.Errorf("%s: no allocation in call %d", c.name, i)
			}
		}
		count := func(refused int, f func()) (least uint64) { // the runtime can allocate beside f
			least = 1 << 20
			for range 10 {
				var before, after runtime.MemStats
				drawing(t, append(make([]byte, refused*c.size), private.Bytes()...), func() {
					runtime.ReadMemStats(&before)
					f()
					runtime.ReadMemStats(&after)
				})
				least = min(least, after.Mallocs-before.Mallocs)
			}
			return least
		}
		generate := func() { _, _ = c.generateKey() }
		if reader, one, six := count(0, func() { rand.Read(room) }), count(0, generate), count(5, generate); six < one+5*(reader+1) {
			t.Errorf("%s: %d allocations for six draws of a key, %d for one", c.name, six, one)
		}
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		if n := testing.AllocsPerRun(50, func() { once.VerifyRaw(digest, signature) }); n > 0 || once.comb != nil {
			t.Errorf("%s: %v allocations in a check under a key seen once, which falls back or has tables", c.name, n)
		}
		if n := testing.AllocsPerRun(20, func() { VerifyRaw(&key.PublicKey, digest, signature) }); n > 10 {
			t.Errorf("%s: %v allocations in VerifyRaw, which makes tables", c.name, n)
		}
		sign, verify := func() { _, _ = private.SignRaw(digest) }, func() { public.VerifyRaw(digest, signature) }
		if a, b := testing.AllocsPerRun(50, sign), testing.AllocsPerRun(50, verify); a > 1 || b > 0 {
			t.Errorf("%s: %v allocations in a signature, %v in a check", c.name, a, b)
		}
	}
}

func BenchmarkStandard(b *testing.B) {
	for _, c := range []elliptic.Curve{elliptic.P256(), elliptic.P384(), elliptic.P521()} {
		key, _ := ecdsa.GenerateKey(c, rand.Reader)
		dh, _ := key.ECDH()
		digest := random(32)
		der, _ := ecdsa.SignASN1(rand.Reader, key, digest)
		for name, f := range map[string]func(){
			"Verify":      func() { ecdsa.VerifyASN1(&key.PublicKey, digest, der) },
			"Sign":        func() { _, _ = ecdsa.SignASN1(rand.Reader, key, digest) },
			"GenerateKey": func() { _, _ = dh.Curve().GenerateKey(rand.Reader) },
			"ECDH":        func() { _, _ = dh.ECDH(dh.PublicKey()) },
		} {
			b.Run(c.Params().Name+"/"+name, func(b *testing.B) {
				for b.Loop() {
					f()
				}
			})
		}
	}
}

var worked uint64

func work3ms(f func()) time.Duration {
	start := time.Now()
	f()
	x := worked
	for i := range uint64(5e6) {
		x = (x ^ i) + 1
	}
	worked = x
	return time.Since(start)
}

func Benchmark(b *testing.B) {
	for _, c := range subjects() {
		key, private, public := c.keys()
		var digests, signatures [256][]byte
		for i := range digests {
			digests[i] = random(c.hash.Size())
			signatures[i], _ = private.SignRaw(digests[i])
		}
		b.Run(c.name+"/Verify", func(b *testing.B) {
			for i := 0; b.Loop(); i++ {
				public.VerifyRaw(digests[i%256], signatures[i%256])
			}
		})
		b.Run(c.name+"/Sign", func(b *testing.B) {
			for i := 0; b.Loop(); i++ {
				_, _ = private.SignRaw(digests[i%256])
			}
		})
		// What a call costs with 3 ms of other work behind it, which dense vector code can slow down.
		b.Run(c.name+"/VerifySpaced", func(b *testing.B) {
			var with, without time.Duration
			for i := 0; b.Loop(); i++ {
				without += work3ms(func() {})
				with += work3ms(func() { public.VerifyRaw(digests[i%256], signatures[i%256]) })
				work3ms(func() {})
			}
			b.ReportMetric(float64(with-without)/float64(b.N), "ns/op")
		})
		der, _ := private.Sign(rand.Reader, digests[0], c.hash)
		peer, _ := key.PublicKey.ECDH()
		kept := c.newPeer(peer, c.secret)
		for name, f := range map[string]func(){
			"VerifyOnce": func() {
				once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
				once.VerifyRaw(digests[0], signatures[0])
			},
			"VerifyASN1":  func() { public.VerifyASN1(digests[0], der) },
			"SignASN1":    func() { _, _ = private.Sign(rand.Reader, digests[0], c.hash) },
			"GenerateKey": func() { k, _ := c.generateKey(); k.PublicKey() },
			"ECDH":        func() { _, _ = private.ECDH(peer) },
			"ECDHBytes":   func() { _, _ = private.ECDHBytes(peer.Bytes()) },
			"ECDHWith":    func() { _, _ = private.ECDHWith(kept) },
		} {
			b.Run(c.name+"/"+name, func(b *testing.B) {
				for b.Loop() {
					f()
				}
			})
		}
		b.Run(c.name+"/NewPublicKey", func(b *testing.B) {
			for b.Loop() {
				_, _ = c.newPublicKey(&key.PublicKey, c.public)
			}
		})
	}
}
