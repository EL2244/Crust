package fastp

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"math/big"
	"testing"
)

func panics(f func()) (did bool) {
	defer func() { did = recover() != nil }()
	f()
	return false
}

// Refusals that the other tests do not reach (see conditions_test.go).
func TestRareRefusals(t *testing.T) {
	p256, _ := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if der, _ := ecdsa.SignASN1(rand.Reader, p256, []byte{1}); VerifyASN1(&p256.PublicKey, []byte{2}, der) {
		t.Error("P-256: a signature of another digest is taken")
	}
	each(t, func(t *testing.T, c subject) {
		key, private, _ := c.keys()
		digest := random(c.hash.Size())
		rs, _ := private.SignRaw(digest)
		if VerifyRaw(&ecdsa.PublicKey{Curve: c.Curve, X: key.X, Y: key.X}, digest, rs) {
			t.Error("point off the curve")
		}
		if _, err := private.Sign(rand.Reader, nil, nil); err == nil {
			t.Error("empty digest")
		}
		// Errors of crypto/ecdsa are passed on, and a key that is overwritten gives no public key.
		dh, _ := key.PublicKey.ECDH()
		broken := &PrivateKey{c: c.curve, standard: &ecdsa.PrivateKey{PublicKey: key.PublicKey, D: c.Params().N}}
		_, err := broken.SignRaw(digest)
		_, err2 := broken.ECDHWith(&Peer{c: c.curve, q: dh.Bytes()[1:]})
		broken.dh = func() (*ecdh.PrivateKey, error) { return broken.standard.ECDH() }
		if _, err := broken.ECDHWith(&Peer{c: c.curve, q: dh.Bytes()}); err == nil {
			t.Error("no error for a key out of range")
		}
		private.x.setWords(new(words))
		if _, err3 := private.Sign(nil, digest[:32], crypto.SHA256); err == nil || err2 == nil || err3 == nil {
			t.Error("no error: ", err, err2, err3)
		}
		if !panics(func() { private.PublicKey() }) {
			t.Error("a public key for 0")
		}
	})
}

// The other tests make curves of their own. The package's curves refuse forgeries too.
func TestExportedRefusals(t *testing.T) {
	for _, c := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
		key, _ := GenerateKey(c)
		public, _ := NewPublicKey(key.PublicKey())
		rs, _ := key.SignRaw([]byte{1})
		der, _ := key.Sign(rand.Reader, []byte{1}, nil)
		if !public.VerifyRaw([]byte{1}, rs) || !public.VerifyASN1([]byte{1}, der) {
			t.Error(c.Params().Name, ": a signature is refused")
		}
		if public.VerifyRaw([]byte{2}, rs) || public.VerifyASN1([]byte{2}, der) ||
			VerifyRaw(key.PublicKey(), []byte{2}, rs) || VerifyASN1(key.PublicKey(), []byte{2}, der) {
			t.Error(c.Params().Name, ": a signature of another digest is taken")
		}
	}
}

// With a base point with x = 0, the nonce 1 gives r = 0.
func TestZeroR(t *testing.T) {
	eachShape(t, plain, func(t *testing.T, c subject) {
		_, private, _ := c.keys()
		base := c.newComb(c.secret, c.sec1(new(big.Int), new(big.Int).ModSqrt(c.Params().B, c.Params().P)), nil)
		c.secret.base = func() *comb { return base }
		for k := range uint64(3) { // the first has s = 0 too
			rs, err := private.signWith(c.secret.work.New().(*work), c.secret.base(), &words{k/2 + 1}, &words{5 * (k % 2)}, make([]byte, 2*c.size))
			if (err == nil) != (k == 2) {
				t.Errorf("case %d: %x, %v", k, rs, err)
			}
		}
	})
}

// In FIPS mode the deterministic signature is that of crypto/ecdsa, also with the curve's own hash function.
func TestStandardDeterministic(t *testing.T) {
	defer func(was bool) { standard = was }(standard)
	subjects() // made before the switch
	standard = true
	for _, c := range subjects() {
		key, private, _ := c.keys()
		digest := random(c.hash.Size())
		got, err := private.Sign(nil, digest, c.hash)
		if want, _ := key.Sign(nil, digest, c.hash); err != nil || !bytes.Equal(got, want) {
			t.Errorf("%s: got %x, %v, want %x", c.name, got, err, want)
		}
	}
}
