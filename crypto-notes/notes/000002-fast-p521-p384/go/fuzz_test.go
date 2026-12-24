package fastp

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"encoding/asn1"
	"math/big"
	"os"
	"strconv"
	"testing"
)

// seeds gives a fuzz target numbers below 2^528, whose words are often all zeros or all ones or which lie next to n or p.
// go test runs 100 seeds, 10 if short, or as many as FASTP_SEEDS says. testdata/fuzz.sh runs the targets under go test -fuzz.
func seeds(f *testing.F) {
	if standard {
		f.Skip("all is left to the standard library")
	}
	count, err := strconv.Atoi(os.Getenv("FASTP_SEEDS"))
	if err != nil {
		count = map[bool]int{false: 100, true: 10}[testing.Short()]
	}
	r := seeded(f)
	number := func() []byte {
		c := []elliptic.Curve{elliptic.P384(), elliptic.P521()}[r.IntN(2)].Params()
		x := edgy(r, []*big.Int{c.N, c.P, new(big.Int).Lsh(big.NewInt(1), 528)}[r.IntN(3)])
		return x.Add(x, big.NewInt(r.Int64N(3))).FillBytes(make([]byte, 67))[1:]
	}
	for i := range count {
		f.Add(number(), number(), append(number(), number()...)[r.IntN(132):], uint8(7*i))
	}
}

// last returns the last c.size bytes of b, after zeros.
func (c subject) last(b []byte) []byte { return append(make([]byte, c.size), b...)[len(b):] }

// scalar makes a number in [1, n − 1] of b, and changes none that is there.
func (c subject) scalar(b []byte) []byte {
	x := new(big.Int).SetBytes(b)
	if x.Mod(x, c.Params().N).Sign() == 0 {
		x.SetInt64(1)
	}
	return c.bytes(x)
}

// Keys are taken and refused as in crypto/ecdsa, and signatures under refused keys are refused.
func FuzzKeys(f *testing.F) {
	seeds(f)
	f.Fuzz(func(t *testing.T, a, b, digest []byte, how uint8) {
		for _, c := range subjects() {
			for _, d := range [][]byte{a, c.last(a), digest} {
				ours, err := c.parsePrivateKey(d)
				theirs, want := ecdsa.ParseRawPrivateKey(c.Curve, d)
				if (err == nil) != (want == nil) || (ours == nil) != (want != nil) || err == nil && !(bytes.Equal(ours.Bytes(), d) && theirs.PublicKey.Equal(ours.Public())) {
					t.Errorf("%s: private key %x", c.name, d)
				}
			}
			private, _ := c.parsePrivateKey(c.scalar(a))
			rs, q, p := c.signature(private.Bytes(), digest, nil), private.makePoint(), c.Params().P
			x, y := new(big.Int).SetBytes(q[1:1+c.size]), new(big.Int).SetBytes(q[1+c.size:])
			how %= 8
			[]func(){func() {}, func() { x.Add(x, p) }, func() { y.Add(y, p) }, func() { y.Sub(y, p) }, func() { y.Neg(y) },
				func() { x.SetBytes(b) }, func() { y.SetBytes(b) }, func() { x, y = new(big.Int), new(big.Int) }}[how]()
			key := &ecdsa.PublicKey{Curve: c.Curve, X: x, Y: y}
			if _, err := c.newPublicKey(key, c.publicOnce); (err == nil) != (how == 0) || VerifyRaw(key, digest, rs) != (how == 0 && len(digest) > 0) {
				t.Errorf("%s: public key %x, %x", c.name, x, y)
			}
		}
	})
}

// Signatures equal those of the references, and verdicts on them and their neighbours those of crypto/ecdsa.
func FuzzSignatures(f *testing.F) {
	seeds(f)
	kept := map[*curve]*PublicKey{}
	f.Fuzz(func(t *testing.T, a, b, digest []byte, how uint8) {
		for _, c := range subjects() {
			d, nonce := c.scalar(a), c.scalar(b)
			if how&1 == 1 {
				d = c.scalar([]byte{7})
			}
			key, _ := ecdsa.ParseRawPrivateKey(c.Curve, d)
			private, _ := c.parsePrivateKey(d)
			public, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
			if how&1 == 1 {
				if kept[c.curve] == nil {
					kept[c.curve], _ = c.newPublicKey(&key.PublicKey, c.public)
				}
				public = kept[c.curve]
			}
			h := append(bytes.Clone(digest), make([]byte, 64)...)[:c.hash.Size()]
			got, _ := private.Sign(nil, h, c.hash)
			if want, _ := key.Sign(nil, h, c.hash); !bytes.Equal(got, want) {
				t.Errorf("%s: key %x, digest %x", c.name, d, h)
			}
			drawing(t, c.last(b)[c.size-32:], func() { got, _ = private.sign(digest, 32) })
			if !bytes.Equal(got, c.signature(d, digest, c.last(b)[c.size-32:])) {
				t.Errorf("%s: key %x, digest %x, drawn %x", c.name, d, digest, b)
			}
			e := c.digest(digest)
			got, _ = private.signWith(c.secret.work.New().(*work), c.secret.base(), new(words).setBytes(nonce), &e, make([]byte, 2*c.size))
			rs := c.signatureWith(d, e.big(), new(big.Int).SetBytes(nonce))
			r, s, n, one := new(big.Int).SetBytes(rs[:c.size]), new(big.Int).SetBytes(rs[c.size:]), c.Params().N, big.NewInt(1)
			if !bytes.Equal(got, rs) && s.Sign() != 0 {
				t.Errorf("%s: key %x, digest %x, nonce %x", c.name, d, digest, nonce)
			}
			changes := []func(){func() {}, func() { s.Sub(n, s) }, func() { r.Sub(n, r) }, func() { r.Add(r, n) }, func() { s.Add(s, n) },
				func() { r.Add(r, one) }, func() { s.Add(s, one) }, func() { r, s = s, r }, func() { r.SetInt64(0) }, func() { s.SetInt64(0) },
				func() { r.Set(n) }, func() { s.Set(n) }, func() { r.Neg(r) }, func() { s.Neg(s) }, func() { r.SetBytes(a) }, func() { s.SetBytes(a) },
				func() { r.SetBit(r, int(how)*2, r.Bit(int(how)*2)^1) }, func() { s.SetBit(s, int(how)*2, s.Bit(int(how)*2)^1) },
				func() { digest = append(bytes.Clone(digest), how) }, func() { digest = digest[:len(digest)*int(how)/256] }}
			changes[int(how/2)%len(changes)]()
			der, _ := asn1.Marshal(struct{ R, S *big.Int }{r, s})
			want := len(digest) > 0 && ecdsa.VerifyASN1(&key.PublicKey, digest, der) // Go 1.26 takes an empty digest
			if public.VerifyASN1(digest, der) != want || c.shipped() && VerifyASN1(&key.PublicKey, digest, der) != want ||
				r.Sign() >= 0 && s.Sign() >= 0 && max(r.BitLen(), s.BitLen()) <= 8*c.size && public.VerifyRaw(digest, c.fixed(r, s)) != want {
				t.Errorf("%s: key %x, digest %x, signature %x, want %v", c.name, d, digest, der, want)
			}
		}
	})
}

// Shared secrets equal those of crypto/ecdh, whatever the peer's scale.
func FuzzECDH(f *testing.F) {
	seeds(f)
	f.Fuzz(func(t *testing.T, a, b, drawn []byte, how uint8) {
		for _, c := range subjects() {
			private, _ := c.parsePrivateKey(c.scalar(a))
			ours, _ := c.ecdh.NewPrivateKey(c.scalar(a))
			theirs, _ := c.ecdh.NewPrivateKey(c.scalar(b))
			want, _ := ours.ECDH(theirs.PublicKey())
			drawing(t, c.last(drawn)[c.size-32:], func() {
				peer := c.newPeer(theirs.PublicKey(), []*shape{c.secret, c.secretOnce}[how&1])
				if got, err := private.ECDHWith(peer); err != nil || !bytes.Equal(got, want) {
					t.Errorf("%s: keys %x, %x, drawn %x", c.name, a, b, drawn)
				}
			})
		}
	})
}
