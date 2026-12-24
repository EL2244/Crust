package fastp

import (
	"bytes"
	"math/big"
	"testing"
)

// The tests in this file give comparisons values that differ in one bit, at every place. Random values cannot show that a
// comparison reads only a part.

func bit(j int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(j)) }

// around returns 0, m, and the numbers of c.size bytes that differ from 0, 1 or m in one bit.
func (c subject) around(m *big.Int) []*big.Int {
	all := []*big.Int{new(big.Int), m}
	for j := range 8 * c.size {
		all = append(all, bit(j), new(big.Int).Xor(bit(0), bit(j)), new(big.Int).Xor(m, bit(j)))
	}
	return all
}

type bentChains struct {
	bent
	chains
}

// bent is a field that hands the results of get to a function first.
type bent struct {
	field
	bend *func(w *words)
}

func (f bent) get(i int) words {
	w := f.field.get(i)
	(*f.bend)(&w)
	return w
}

// bent returns a copy of c whose workspaces pass each result of get to *bend.
func (c subject) bent(bend *func(w *words)) subject {
	*bend = func(*words) {}
	own := *c.curve
	for _, s := range []**shape{&own.public, &own.publicOnce, &own.secret} {
		was := *s
		*s = &shape{columns: was.columns, teeth: was.teeth, count: was.count, offset: was.offset, started: was.started,
			secret: was.secret, once: was.once, base: was.base}
		(*s).work.New = func() any {
			w := was.work.New().(*work)
			if lanes, ok := w.field.(chains); ok {
				w.field = bentChains{bent{w.field, bend}, lanes}
			} else {
				w.field = bent{w.field, bend}
			}
			return w
		}
	}
	return subject{&own, c.name}
}

// r and s are taken in [1, n − 1], and a valid signature is refused if a side of the last comparison is off by a bit.
func TestCompareSignature(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		var bend func(*words)
		c = c.bent(&bend)
		key, private, public := c.keys()
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		digest := random(c.hash.Size())
		rs, _ := private.SignRaw(digest)
		for _, k := range []*PublicKey{public, once} {
			gets := 0
			if bend = func(*words) { gets++ }; !k.VerifyRaw(digest, rs) {
				t.Fatal("refused")
			}
			n := c.Params().N
			for _, x := range c.around(n) { // the comparison holds, and the range decides
				for _, rs := range [][]byte{c.fixed(x, big.NewInt(7)), c.fixed(big.NewInt(7), x)} {
					left := gets
					bend = func(w *words) {
						if left--; left < 2 {
							*w = words{}
						}
					}
					if k.VerifyRaw(digest, rs) != (x.Sign() > 0 && x.Cmp(n) < 0) {
						t.Fatalf("%x", rs)
					}
				}
			}
			for side := range 2 {
				for j := range c.bits {
					n := 0
					bend = func(w *words) {
						if n++; n == gets-side {
							w[j/64] ^= 1 << (j % 64)
						}
					}
					if k.VerifyRaw(digest, rs) {
						t.Fatalf("once %v, side %d, bit %d", k.shape.once, side, j)
					}
				}
			}
		}
	})
}

// A point is refused if y² − b and x³ − 3x differ in one bit, or if a coordinate is not below p.
func TestComparePoint(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		private, _ := c.generateKey()
		p, b := c.Params().P, c.Params().B
		taken := func(x, y *big.Int) bool {
			_, err := private.ECDHBytes(append([]byte{4}, c.fixed(x, y)...))
			return err == nil
		}
		above := func(x *big.Int, j int) *big.Int { // a y with y² − b = x³ − 3x but for bit j, or nil
			y := new(big.Int).Mul(x, x)
			y.Mod(y.Mul(y.Sub(y, big.NewInt(3)), x), p)
			if j >= 0 {
				y.Xor(y, bit(j))
			}
			if y.Cmp(p) >= 0 {
				return nil
			}
			return y.ModSqrt(y.Mod(y.Add(y, b), p), p)
		}
		x, y := bit(100), (*big.Int)(nil)
		for j := range c.bits {
			for y = nil; y == nil; y = above(x, j) {
				x.Add(x, bit(0))
			}
			if taken(x, y) {
				t.Fatal("off the curve by bit ", j)
			}
		}
		for y = nil; y == nil; y = above(x, -1) {
			x.Add(x, bit(0))
		}
		if !taken(x, y) || taken(new(big.Int).Add(x, p), y) {
			t.Error("x, x + p")
		}
		var bend func(*words)
		f := frame{c.bent(&bend).secret.work.New().(*work).field, head.at + head.n}
		bend = func(w *words) { *w = words{} } // the equation holds, and the range decides
		x1, y1 := f.take(1), f.take(1)
		for _, z := range c.around(p) {
			if below := z.Cmp(p) < 0; c.point(f, x1, y1, append([]byte{4}, c.fixed(z, y)...)) != below ||
				c.point(f, x1, y1, append([]byte{4}, c.fixed(x, z)...)) != below {
				t.Fatalf("%x", z)
			}
		}
	})
}

// isZero, inRange and reduce read every bit, and so does the early end of an inversion.
func TestCompareWords(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		for _, md := range []*modulus{c.p, c.n} {
			m, scale := c.Params().P, bit(0)
			if md == c.n {
				m, scale = c.Params().N, bit(64*md.size-1)
			}
			for j := range 576 {
				for _, x := range []*big.Int{bit(j), new(big.Int).Xor(m, bit(j)), new(big.Int).Add(m, bit(min(j, 574))), new(big.Int).Sub(bit(j), bit(0))} {
					w, below := wordsOf(x), x.Cmp(m) < 0
					if w.isZero() == 1 != (x.Sign() == 0) || md.inRange(&w) == 1 != (below && x.Sign() > 0) {
						t.Fatalf("%x", x)
					}
					if x.Cmp(new(big.Int).Add(m, m)) < 0 && md.reduce(&w) != wordsOf(new(big.Int).Mod(x, m)) {
						t.Fatalf("reduce %x", x)
					}
					if below && x.Sign() > 0 {
						want := new(big.Int).ModInverse(x, m)
						if md.inverse(&w, true) != wordsOf(want.Mod(want.Mul(want, scale), m)) {
							t.Fatalf("inverse %x", x)
						}
					}
				}
			}
		}
	})
}

// Keys are taken in [1, n − 1], and are equal in all bits or not at all.
func TestCompareKeys(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		n := c.Params().N
		key, private, _ := c.keys()
		for _, x := range append(c.around(n), c.around(key.D)[2:]...) {
			other, err := c.parsePrivateKey(x.FillBytes(make([]byte, c.size)))
			if (err == nil) != (x.Sign() > 0 && x.Cmp(n) < 0) || err == nil && (private.Equal(other) || other.Equal(private) || !other.Equal(other)) {
				t.Fatalf("%x: %v", x, err)
			}
		}
	})
}

// Nonces are taken in [1, n − 1]. Values of one bit are not taken for zero: a denominator, r and s in signing, and a denominator in verification, where
// the key for crypto/ecdsa is spoilt.
func TestCompareZero(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		var bend func(*words)
		c = c.bent(&bend)
		key, private, public := c.keys()
		n, g, f := c.Params().N, c.secret.base(), c.secret.work.New().(*work)
		digest, room := random(c.hash.Size()), make([]byte, 2*c.size)
		rs, _ := private.SignRaw(digest)
		public.q = nil
		nonce := big.NewInt(5)
		r, _ := c.ScalarBaseMult(nonce.Bytes())
		sign := func(e *big.Int) error {
			k, e2 := wordsOf(nonce), wordsOf(e)
			_, err := private.signWith(f, g, &k, &e2, room)
			return err
		}
		for _, x := range c.around(n) {
			if k := wordsOf(x); (func() error { _, err := private.signWith(f, g, &k, &words{1}, room); return err }() == nil) != (x.Sign() > 0 && x.Cmp(n) < 0) {
				t.Fatalf("nonce %x", x)
			}
		}
		var signing, verifying int
		bend = func(*words) { signing++ }
		_ = sign(bit(0))
		bend = func(*words) { verifying++ }
		public.VerifyRaw(digest, rs)
		for j := range c.bits {
			at := func(place int) {
				n := 0
				bend = func(w *words) {
					if n++; n == place {
						*w = wordsOf(bit(j))
					}
				}
			}
			half := wordsOf(nonce)
			if at(signing - 1); func() bool { _, failed := c.multiple(f, g, &half, nil, false); return failed == 1 }() {
				t.Fatal("denominator, bit ", j)
			}
			if at(signing); sign(bit(0)) != nil || !bytes.Equal(room[:c.size], c.bytes(bit(j))) {
				t.Fatal("r, bit ", j)
			}
			if at(verifying - 2); !public.VerifyRaw(digest, rs) {
				t.Fatal("denominator in verification, bit ", j)
			}
			at(0)
			e := new(big.Int).Mul(bit(j), nonce)
			if err := sign(e.Mod(e.Sub(e, new(big.Int).Mul(r, key.D)), n)); err != nil || !bytes.Equal(room[c.size:], c.bytes(bit(j))) {
				t.Fatal("s, bit ", j, err)
			}
		}
	})
}
