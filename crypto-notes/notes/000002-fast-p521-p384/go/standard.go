package fastp

import (
	"crypto"
	"crypto/ecdsa"
	"crypto/rand"
	"runtime"
	"sync"
)

// This file has the work on secrets that is left to the standard library. That can wait, so the goroutine is not pinned.

// seats bounds the threads that wait with their goroutines, of which Go allows 10,000 (TestSeats).
var seats = make(chan struct{}, 512)

// hold keeps the goroutine on its thread until letGo, if AroundSecrets has a function, and tells that.
func hold() (f func(begin bool)) {
	if p := around.Load(); p != nil && *p != nil {
		f = *p
		seats <- struct{}{}
		runtime.LockOSThread()
		f(true)
	}
	return f
}

func letGo(f func(begin bool)) {
	if f != nil {
		f(false)
		runtime.UnlockOSThread()
		<-seats
	}
}

func (c *curve) generateStandard() (*PrivateKey, error) {
	key, err := c.drawStandard()
	if err != nil {
		return nil, err
	}
	return NewPrivateKey(key)
}

func (c *curve) drawStandard() (*ecdsa.PrivateKey, error) {
	defer letGo(hold())
	return ecdsa.GenerateKey(c.Curve, rand.Reader)
}

func (k *PrivateKey) parseStandard(d []byte) (err error) {
	defer letGo(hold())
	k.standard, err = ecdsa.ParseRawPrivateKey(k.c.Curve, d)
	k.dh = sync.OnceValues(k.standard.ECDH)
	return err
}

func (k *PrivateKey) signStandard(digest []byte, opts crypto.SignerOpts) ([]byte, error) {
	defer letGo(hold())
	return k.standard.Sign(nil, digest, opts)
}

func (k *PrivateKey) signRawStandard(digest []byte) ([]byte, error) {
	defer letGo(hold())
	r, s, err := ecdsa.Sign(rand.Reader, k.standard, digest)
	if err != nil {
		return nil, err
	}
	return append(r.FillBytes(make([]byte, k.c.size, 2*k.c.size)), s.FillBytes(make([]byte, k.c.size))...), nil
}

func (k *PrivateKey) ecdhStandard(peer *Peer) ([]byte, error) {
	public, err := k.c.ecdh.NewPublicKey(peer.q)
	if err != nil {
		return nil, err
	}
	defer letGo(hold())
	key, err := k.dh()
	if err != nil {
		return nil, err
	}
	return key.ECDH(public)
}
