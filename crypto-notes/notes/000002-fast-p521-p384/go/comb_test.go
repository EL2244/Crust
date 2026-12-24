package fastp

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"math/big"
	"reflect"
	"slices"
	"strings"
	"testing"
)

// eachShape runs f on the portable fields with the shapes of all configs, also of those that this processor lacks.
func eachShape(t *testing.T, wrap func(field, int) field, f func(t *testing.T, c subject)) {
	for name := range shapes {
		_, kind, _ := strings.Cut(name, "/")
		for _, c := range subjects() {
			if c.name == name[:5]+"/go" && !standard {
				newField := map[int]func(int) field{384: newField384, 521: newField521}[c.bits]
				c.curve = newCurve(c.Curve, c.ecdh, c.hash, []config{{name: kind, newField: func(n int) field { return wrap(newField(n), n) }}})
				t.Run(name, func(t *testing.T) { t.Parallel(); f(t, c) })
			}
		}
	}
}

func plain(f field, _ int) field { return f }

func (c subject) shapes() []*shape { return []*shape{c.public, c.secret, c.publicOnce, c.secretOnce} }

// The digits add up to 2k − n.
func TestDigits(t *testing.T) {
	eachShape(t, plain, func(t *testing.T, c subject) {
		for _, s := range c.shapes() {
			for _, k := range residues(t, c.n.m.big()) {
				u, sum, d := wordsOf(k), new(big.Int), make([]uint16, s.columns)
				u.add(&u, &s.offset)
				for m := range s.count {
					s.digits(d, &u, m, s.secret)
					for j, digit := range d {
						if s.secret != (digit&mark != 0) {
							t.Fatal("mark")
						}
						lo, top := s.first(m), s.first(m+1)-1
						for v := lo; v <= top; v++ {
							plus := (int(digit>>1)|1<<(top-lo))>>(v-lo)&1 ^ int(digit&1)
							sum.Add(sum, new(big.Int).Lsh(big.NewInt(int64(2*plus-1)), uint(s.columns*v+j)))
						}
					}
				}
				if sum.Add(sum, c.n.m.big()).Cmp(new(big.Int).Lsh(k, 1)) != 0 {
					t.Fatalf("digits of %x", k)
				}
			}
		}
	})
}

// TestShapes checks the conditions under which no addition of sum meets equal x-coordinates, but by a relation between two
// different points: a column, which is below 2^places/(2^columns − 1), stays below n − 2, and the
// start's share can be taken from the offset.
func TestShapes(t *testing.T) {
	eachShape(t, plain, func(t *testing.T, c subject) {
		for _, s := range c.shapes() {
			// orders ends at 11 teeth. Scans take up to 256 entries on arm64 and 64 in avx2; words takes columns in fours.
			teeth, most := (s.teeth-1)/s.count+1, 9
			if strings.HasSuffix(t.Name(), "avx2") {
				most = 7
			}
			if fours := strings.HasSuffix(t.Name(), "words"); teeth >= len(orders()) || s.secret && (teeth > most || fours && s.columns%4 != 0) {
				t.Errorf("%d columns, tables of %d teeth", s.columns, teeth)
			}
			column, radix := new(big.Int).Lsh(big.NewInt(1), uint(s.columns*s.teeth)), new(big.Int).Lsh(big.NewInt(1), uint(s.columns))
			share := new(big.Int).Sub(s.offset.big(), s.started.big())
			if share.Cmp(radix) != 0 || s.started.big().BitLen() > s.columns*s.teeth || s.columns < 2 || s.once && s.count != 1 ||
				column.Div(column, radix.Sub(radix, big.NewInt(1))).Add(column, big.NewInt(2)).Cmp(c.Params().N) >= 0 {
				t.Errorf("%d columns, %d tables", s.columns, s.count)
			}
		}
	})
}

// TestEdgeScalars tries the scalars at which a plain last addition over a column or a table would fail (chapter 6),
// small ones, ones whose signs repeat, and their neighbours.
func TestEdgeScalars(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		theirs, _ := c.ecdh.GenerateKey(rand.Reader)
		for _, s := range []*shape{c.secret, c.secretOnce} {
			peer, n, ones := c.newPeer(theirs.PublicKey(), s), c.Params().N, new(big.Int).Lsh(big.NewInt(1), 600)
			ones.Sub(ones, big.NewInt(1))
			centres := []*big.Int{new(big.Int), new(big.Int).Rsh(n, 1)}
			for m := range s.count {
				for _, mask := range []*big.Int{columnValue(s, ones, 0, m, m+1), columnValue(s, ones, 0, m, s.count), columnValue(s, ones, 0, 0, m+1)} {
					centres = append(centres, mask, new(big.Int).Xor(n, new(big.Int).Lsh(mask, 1)), new(big.Int).Xor(n, new(big.Int).Lsh(mask, uint(s.columns))))
				}
			}
			for _, centre := range centres {
				for i := int64(-1); i <= 1; i++ {
					d := new(big.Int).Add(centre, big.NewInt(i))
					if d.Mod(d, n).Sign() != 0 {
						private, _ := c.parsePrivateKey(d.FillBytes(make([]byte, c.size)))
						ours, _ := c.ecdh.NewPrivateKey(private.Bytes())
						want, _ := ours.ECDH(theirs.PublicKey())
						if got, _ := private.ECDHWith(peer); !bytes.Equal(got, want) || !bytes.Equal(private.makePoint(), ours.PublicKey().Bytes()) {
							t.Errorf("scalar %x", d)
						}
					}
				}
			}
		}
	})
}

// A secret multiple, as in signing, key generation and ECDH, leaves its pooled memory as new, and touches no entry by address.
func TestSecretsCleared(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		for _, s := range []*shape{c.secret, c.secretOnce} {
			w, fresh := s.work.New().(*work), s.work.New().(*work)
			p := c.secret.base()
			if s.once {
				c.seen(w, c.sec1(c.Params().Gx, c.Params().Gy), &c.half)
				p = &w.once
			}
			if c.multiple(w, p, &c.rr, new(words), false); !reflect.DeepEqual(w.once.tables, fresh.once.tables) || spelt(w.field) != spelt(fresh.field) || w.digits != fresh.digits || w.touched != 0 {
				t.Errorf("the workspace is not as new after a multiple (once: %v)", s.once)
			}
		}
	})
}

// columnValue returns the multiple of the point that column j of tables from ≤ m < to stands for.
func columnValue(s *shape, u *big.Int, j, from, to int) *big.Int {
	sum := new(big.Int)
	for v := s.first(from); v < s.first(to); v++ {
		sign := big.NewInt(int64(2*u.Bit(s.columns*v+j)) - 1)
		sum.Add(sum, sign.Lsh(sign, uint(s.columns*v)))
	}
	return sum
}

// TestUndecided makes signatures, under keys solved for the purpose, for which an addition meets equal or opposite points,
// so that VerifyRaw is inconclusive and falls back: the first entries of G and of a kept key, or a column of G and of a
// key seen once.
func TestUndecided(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		n, misnamed := c.Params().N, *c.curve
		misnamed.Curve = elliptic.P256() // only the fallback reads it
		for try := range 2 * (1 + c.public.columns) {
			s, column, offsets := c.publicOnce, try/2-1, []words{c.public.offset, c.publicOnce.started}
			if column < 0 {
				s, offsets = c.public, []words{c.public.started, c.public.offset}
			}
			var u, point [2]*big.Int
			for i, s := range []*shape{c.public, s} {
				half, _ := rand.Int(rand.Reader, n)
				signs := new(big.Int).Add(half, offsets[i].big())
				if point[i] = columnValue(s, signs, 0, 0, 1); column >= 0 {
					point[i] = columnValue(s, signs, column, 0, s.count)
				}
				u[i] = half.Lsh(half, 1)
			}
			d := new(big.Int).ModInverse(point[1].Mod(point[1], n), n)
			d.Mul(d, point[0]).Mul(d, big.NewInt(int64(try%2*2-1))).Mod(d, n)
			key, _ := ecdsa.ParseRawPrivateKey(c.Curve, c.bytes(d))
			k := new(big.Int).Mul(u[1], d)
			nonce, _ := c.ecdh.NewPrivateKey(c.bytes(k.Add(k, u[0]).Mod(k, n)))
			public, _ := c.newPublicKey(&key.PublicKey, s)
			for i, r := range []*big.Int{new(big.Int).SetBytes(nonce.PublicKey().Bytes()[1 : 1+c.size]), big.NewInt(12345)} {
				sv := new(big.Int).ModInverse(u[1], n)
				sv.Mul(sv, r.Mod(r, n)).Mod(sv, n)
				e := new(big.Int).Mul(u[0], sv)
				digest, rs := c.bytes(e.Mod(e, n).Lsh(e, uint(8*c.size-c.bits))), c.fixed(r, sv)
				if public.standardVerify(digest, rs) != (i == 0) || public.VerifyRaw(digest, rs) != (i == 0) {
					t.Error("try ", try, ", signature ", i)
				}
				other := *public
				if other.c = &misnamed; other.VerifyRaw(digest, rs) {
					t.Error("try ", try, ": the fallback was not taken")
				}
			}
		}
	})
}

// The sizes that the documentation gives.
func TestSizes(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		for s, bounds := range map[*shape][2]int{c.public: {195e3, 455e3}, c.secret: {32e3, 110e3}} {
			if size := 8 * len(slices.Concat(s.base().tables...)); size < bounds[0] || size > bounds[1] {
				t.Error(size, " bytes")
			}
		}
	})
}

// weighing is a field that also follows weights. The programs of comb.go do not branch on data, so one run is a proof.
type weighing struct {
	field
	t      *testing.T
	weight []int
}

// note gives d[i] the weight one + ka·(that of a[i]) + kb·(that of b[i]).
func (f weighing) note(d, a, b vec, one, ka, kb int) {
	for i := range d.n {
		w := one + ka*max(1, f.weight[a.at+i%a.n]) + kb*max(1, f.weight[b.at+i%b.n])
		if f.weight[d.at+i] = w; w > maxWeight {
			f.t.Error("a sum has weight ", w)
		}
	}
}
func (f weighing) mul(d, a, b vec) { f.note(d, a, b, 1, 0, 0); f.field.mul(d, a, b) }
func (f weighing) sqr(d, a vec)    { f.note(d, a, a, 1, 0, 0); f.field.sqr(d, a) }
func (f weighing) sub(d, a, b vec) { f.note(d, a, b, 1, 0, 0); f.field.sub(d, a, b) }
func (f weighing) add(d, a, b vec) { f.note(d, a, b, 0, 1, 1); f.field.add(d, a, b) }
func (f weighing) mov(d, a vec)    { f.note(d, a, a, 0, 1, 0); f.field.mov(d, a) }

// Stale weights under set, pick and scan can only be too high.
func TestWeights(t *testing.T) {
	eachShape(t, func(f field, n int) field { return weighing{f, t, make([]int, n)} }, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		digest := random(c.hash.Size())
		rs, _ := private.SignRaw(digest)
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		peer, _ := private.PublicKey().ECDH()
		dh, _ := key.ECDH()
		want, _ := dh.ECDH(peer)
		kept, _ := private.ECDHWith(c.newPeer(peer, c.secret))
		if got, _ := private.ECDH(peer); !bytes.Equal(got, want) || !bytes.Equal(kept, want) || !public.VerifyRaw(digest, rs) || !once.VerifyRaw(digest, rs) {
			t.Error("wrong results")
		}
	})
}

// The methods that keep work and frame from being fields.
var (
	_ func(*work)           = (*work).pick
	_ func(frame, struct{}) = frame.clear
)
