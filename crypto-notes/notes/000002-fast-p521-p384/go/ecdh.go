package fastp

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"errors"
	"runtime"
)

// multiple returns the x-coordinate of [2k]P for the comb of P and a secret k in [1, n − 1]. Unless y is nil, it gets
// twice the y-coordinate. f is cleared, and k if it is spent. After a zero denominator in sum, which is excluded, failed
// is 1 and x is 0.
func (c *curve) multiple(f *work, p *comb, k, y *words, spent bool) (x words, failed uint64) {
	var u words
	u.add(k, &p.started)
	if spent {
		clear(k[:]) // as x in times
	}
	vx, vy, powers := f.secretSum(p, &u)
	u = f.get(powers.at)
	failed = u.isZero()
	if y != nil {
		c.affine(f.field, vx, vy, powers, false)
		*y = f.get(vy.at)
	} else {
		f.set(powers.at, c.p.inverse(&u, false))
		f.mul(vx, vx, powers.elem(0))
	}
	x = f.get(vx.at)
	f.drain()
	f.clear()
	clear(f.digits[:])
	for _, t := range f.once.tables {
		clear(t)
	}
	return x, failed
}

// wipeNear zeroes the stack just below its caller (secrets.go).
//
//go:noinline
func wipeNear() {
	var b [1536]byte
	retain(&b[0])
}

//go:noinline
func retain(*byte) {}

// times is multiple for [d]P.
func (k *PrivateKey) times(f *work, p *comb, y *words) (x words, failed uint64) {
	x.setLimbs(&k.x)
	clearRegisters()
	half := k.c.n.mul(&x, &k.c.half)
	clear(x[:]) // Granite Rapids' prefetcher reads 16 words ahead of the loop over half
	wipeNear()
	return k.c.multiple(f, p, &half, y, true)
}

// GenerateKey draws a private key for elliptic.P384() or elliptic.P521() from [rand.Read], which follows a replaced
// [rand.Reader]. crypto/ecdsa ignores it since Go 1.26.
func GenerateKey(curve elliptic.Curve) (*PrivateKey, error) {
	c, err := curveOf(curve)
	if err != nil {
		return nil, err
	}
	return c.generateKey()
}

func (c *curve) generateKey() (k *PrivateKey, err error) {
	if standard {
		return c.generateStandard()
	}
	g := c.secret.base()
	k = &PrivateKey{c: c}
	k.made[0].Do(func() {}) // the loop makes q
	// unpin clears the signal stack of one thread. So the goroutine keeps its thread from the draw to the pin, unless the
	// reader has been replaced: that may wait or panic, and its bytes pass through the heap.
	lock, done := systemReader(), false
	draw := func(f *work) {
		k.q = make([]byte, 1+2*c.size)
		if lock {
			runtime.LockOSThread()
		}
		rand.Read(f.data[:c.size])
	}
	take := func(f *work) {
		if lock {
			runtime.UnlockOSThread()
		}
		d := f.data[:c.size]
		d[0] &= 0xff >> (8*c.size - c.bits)
		done = k.set(d)
		clear(d)
		if done {
			k.multiply(f, g, k.q)
		}
	}
	for { // uniform on [1, n − 1] by rejection, as in FIPS 186-5, A.2.2
		if g.secretly(draw, take); done {
			break
		}
	}
	if k.q[0] != 4 {
		return nil, errZero
	}
	return k, nil
}

var errZero = errors.New("fastp: internal error: a denominator is zero")

// Bytes returns a copy of the scalar, big-endian in 48 or 66 bytes.
func (k *PrivateKey) Bytes() (d []byte) {
	secretly(func() { d = make([]byte, k.c.size) }, func() { k.scalar(d) })
	return d
}

// Equal says whether x is a *PrivateKey with the same scalar on the same curve.
func (k *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok {
		return false
	}
	same := k.c == other.c // a nil key panics here, where that can be recovered
	var equal *uint64      // on the heap, for the allocation that secretly wants
	secretly(func() { equal = new(uint64) }, func() {
		var a, b words
		b.sub(a.setLimbs(&k.x), b.setLimbs(&other.x))
		*equal = b.isZero()
	})
	return same && *equal == 1
}

// PublicKey returns the public key, which is computed at the first call and must not be changed. Its
// methods Bytes and ECDH give other forms.
func (k *PrivateKey) PublicKey() *ecdsa.PublicKey { return k.public() }

// PublicKeyBytes returns the public key in the uncompressed form of SEC 1, as PublicKey().Bytes() does.
func (k *PrivateKey) PublicKeyBytes() []byte { return bytes.Clone(k.point()) }

// Public returns PublicKey().
func (k *PrivateKey) Public() crypto.PublicKey { return k.public() }

func (k *PrivateKey) public() *ecdsa.PublicKey {
	k.made[1].Do(func() { k.key, _ = ecdsa.ParseUncompressedPublicKey(k.c.Curve, k.point()) })
	if k.key == nil {
		panic("fastp: internal error: the public key is not on the curve")
	}
	return k.key
}

func (k *PrivateKey) point() []byte {
	k.made[0].Do(func() { k.q = k.makePoint() })
	if k.q[0] != 4 {
		panic(errZero)
	}
	return k.q
}

// makePoint returns [d]G in the uncompressed form of SEC 1.
func (k *PrivateKey) makePoint() (q []byte) {
	if k.standard != nil {
		q, _ := k.standard.PublicKey.Bytes()
		return q
	}
	g := k.c.secret.base()
	g.secretly(func(*work) { q = make([]byte, 1+2*k.c.size) }, func(f *work) { k.multiply(f, g, q) })
	return q
}

// multiply writes [d]G in that form to q, with a first byte of 0 after a zero denominator.
func (k *PrivateKey) multiply(f *work, g *comb, q []byte) {
	var y words
	x, failed := k.times(f, g, &y)
	y.halve(&k.c.p.m)
	q[0] = byte(-failed&4 ^ 4)
	x.fillBytes(q[1 : 1+k.c.size])
	y.fillBytes(q[1+k.c.size:])
}

// A Peer is a public key with stored tables, for many calls of ECDH. It holds up to 110 KB of them, which take as long to
// make as several calls of [PrivateKey.ECDH]. It is safe for concurrent use.
type Peer struct {
	c    *curve
	q    []byte // SEC 1
	comb *comb  // nil if standard, or if the peer is seen once
}

// NewPeer prepares key, which has to be on ecdh.P384() or ecdh.P521(). It reads 32 bytes from [rand.Read].
func NewPeer(key *ecdh.PublicKey) (*Peer, error) {
	switch key.Curve() {
	case ecdh.P384():
		return p384().newPeer(key, p384().secret), nil
	case ecdh.P521():
		return p521().newPeer(key, p521().secret), nil
	}
	return nil, errors.New("fastp: the curve must be ecdh.P384() or ecdh.P521()")
}

func (c *curve) newPeer(key *ecdh.PublicKey, s *shape) *Peer {
	if standard || s.once { // once: in tests
		return &Peer{c: c, q: key.Bytes()}
	}
	var factor words
	return &Peer{c, key.Bytes(), c.newComb(s, key.Bytes(), factor.draw())}
}

// draw sets w to 2^256 plus 32 random bytes: not zero, and below p. At a scale that it cannot foresee, a peer cannot
// give the form of an address to a word that the private key selects: Apple's M2 would load from it, whatever DIT says.
func (w *words) draw() *words {
	var b [33]byte
	rand.Read(b[1:])
	b[0] = 1
	w.setBytes(b[:])
	clear(b[:])
	return w
}

// ECDH returns the secret shared with a peer that is seen once: the x-coordinate of the multiple, as the method of
// [ecdh.PrivateKey] does. It reads 32 bytes from [rand.Read].
func (k *PrivateKey) ECDH(peer *ecdh.PublicKey) ([]byte, error) {
	if peer.Curve() != k.c.ecdh {
		return nil, errCurves
	}
	return k.ECDHBytes(peer.Bytes())
}

// ECDHBytes is ECDH for a public key in the uncompressed form of SEC 1. It spares the passage through crypto/ecdh, and
// refuses points that are not on the curve.
func (k *PrivateKey) ECDHBytes(peer []byte) ([]byte, error) {
	return k.ECDHWith(&Peer{c: k.c, q: peer})
}

var errCurves = errors.New("fastp: the keys are on different curves")

// ECDHWith is ECDH for a peer that comes back.
func (k *PrivateKey) ECDHWith(peer *Peer) ([]byte, error) {
	if peer.c.bits != k.c.bits {
		return nil, errCurves
	}
	if k.standard != nil {
		return k.ecdhStandard(peer)
	}
	s, p, secret, failed := k.c.secret, peer.comb, make([]byte, k.c.size), uint64(0)
	if p == nil {
		s = k.c.secretOnce
	}
	s.secretly(func(f *work) {
		if p == nil && k.c.seen(f, peer.q, new(words).draw()) {
			p = &f.once
		}
	}, func(f *work) {
		if p == nil {
			return
		}
		var x words
		x, failed = k.times(f, p, nil)
		x.fillBytes(secret)
	})
	if p == nil {
		return nil, errors.New("fastp: invalid public key")
	}
	if failed == 1 {
		return nil, errZero
	}
	return secret, nil
}
