package fastp

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha512"
	"encoding/asn1"
	"errors"
	"hash"
	"math"
	"math/big"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"syscall"
	"testing"
	"time"
)

// With a base point whose x-coordinate is n or more, the nonce 1 gives r = x − n.
func TestLargeAbscissa(t *testing.T) {
	eachShape(t, plain, func(t *testing.T, c subject) {
		_, private, _ := c.keys()
		params, y := c.Params(), (*big.Int)(nil)
		r, x := big.NewInt(0), new(big.Int)
		for y == nil {
			x.Add(params.N, r.Add(r, big.NewInt(1)))
			y = new(big.Int).Exp(x, big.NewInt(3), nil)
			y = y.ModSqrt(y.Sub(y, new(big.Int).Mul(x, big.NewInt(3))).Add(y, params.B).Mod(y, params.P), params.P)
		}
		base := c.newComb(c.secret, c.sec1(x, y), nil)
		c.secret.base = func() *comb { return base }
		rs, _ := private.signWith(c.secret.work.New().(*work), c.secret.base(), &words{1}, &words{5}, make([]byte, 2*c.size))
		s := new(big.Int).Mul(r, new(big.Int).SetBytes(private.Bytes()))
		if want := c.fixed(r, s.Add(s, big.NewInt(5)).Mod(s, params.N)); !bytes.Equal(rs, want) {
			t.Errorf("got %x, want %x", rs, want)
		}
	})
}

// Digests are reduced; lengths count, not capacities; an empty digest and a negative s are refused even where the
// numbers would fit.
func TestInputs(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		n := new(big.Int).Lsh(new(big.Int).Add(c.Params().N, big.NewInt(7)), uint(8*c.size-c.bits))
		if e := c.digest(n.FillBytes(make([]byte, c.size))); e != (words{7}) {
			t.Errorf("n + 7 is read as %x", e)
		}
		rs, _ := private.signWith(c.secret.work.New().(*work), c.secret.base(), &words{9}, new(words), make([]byte, 2*c.size))
		if zeros := make([]byte, 8); !public.VerifyRaw(zeros, rs) || public.VerifyRaw(zeros[:0], rs) ||
			!VerifyRaw(&key.PublicKey, zeros, slices.Grow(rs, 1000)) {
			t.Error("the digest 0")
		}
		digest := random(c.hash.Size() + 1)[:c.hash.Size()]
		_, err := private.SignRaw(digest[:0])
		der, err2 := private.Sign(rand.Reader, digest, c.hash)
		if err == nil || err2 != nil {
			t.Error("capacities: ", err, err2)
		}
		var sig struct{ R, S *big.Int }
		_, _ = asn1.Unmarshal(der, &sig)
		for _, x := range []*big.Int{sig.R, sig.S} {
			x.Neg(x)
			if negative, _ := asn1.Marshal(sig); public.VerifyASN1(digest, negative) {
				t.Error("a negative number is taken")
			}
			x.Neg(x)
		}
	})
}

// The exported functions take the shapes meant for them, and not the standard library's code.
func TestPaths(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	for _, c := range []*curve{p384(), p521()} {
		key, _ := GenerateKey(c.Curve)
		dh, _ := key.PublicKey().ECDH()
		peer, _ := NewPeer(dh)
		public, _ := NewPublicKey(key.PublicKey())
		if peer.comb.shape != c.secret || public.comb.shape != c.public || c.public.secret || c.publicOnce.secret || !c.secret.secret ||
			!c.secretOnce.secret || c.public.once || c.secret.once || !c.publicOnce.once || !c.secretOnce.once {
			t.Error("shapes")
		}
		der, _ := key.Sign(rand.Reader, []byte{1}, nil)
		base, calls := c.public.base, 0
		c.public.base = func() *comb { calls++; return base() }
		if VerifyASN1(key.PublicKey(), []byte{1}, der); calls != 1 {
			t.Error("VerifyASN1")
		}
		c.public.base = base
		scratch := c.secretOnce.work.New
		for c.secretOnce.work.New = func() any { calls++; return nil }; calls == 1; { // empties the pool
			c.secretOnce.work.Get()
		}
		c.secretOnce.work.New = func() any { calls++; return scratch() }
		if _, _ = key.ECDH(dh); calls != 3 {
			t.Error("ECDH")
		}
		c.secretOnce.work.New = scratch
	}
}

// In FIPS mode no field is made, and no state of a hash function.
func TestStandardDoesAll(t *testing.T) {
	defer func(was bool) { standard = was }(standard)
	subjects() // made before the switch
	standard = true
	for _, s := range subjects() {
		c := newCurve(s.Curve, s.ecdh, s.hash, []config{{name: "go", newField: func(int) field { panic("a field is made") }}})
		key, private, public := subject{curve: c}.keys()
		dh, _ := key.PublicKey.ECDH()
		rs, _ := private.SignRaw([]byte{1})
		verify := func(q []byte) bool { return (&PublicKey{c: c, q: q, shape: c.publicOnce}).VerifyRaw([]byte{1}, rs) } // VerifyBytes on c
		if _, err := private.ECDHBytes(dh.Bytes()[1:]); err == nil || verify(dh.Bytes()[1:]) || !verify(dh.Bytes()) {
			t.Error(s.name, ": keys in bytes")
		}
		c.newPeer(dh, c.secret)
		_, err := private.ECDH(dh)
		if fresh, _ := c.generateKey(); !public.VerifyRaw([]byte{1}, rs) || err != nil || !private.PublicKey().Equal(&key.PublicKey) ||
			c.first != ([2]state{}) || cap(rs) != len(rs) || fresh.c == c { // NewPrivateKey takes the package's curve
			t.Error(s.name)
		}
	}
}

// child runs some tests in another process, with a setting of GODEBUG.
func child(tests, setting string) ([]byte, error) {
	self, _ := os.Executable()
	c := exec.Command(self, "-test.run=^("+tests+")$")
	c.Env = append(os.Environ(), "FASTP_CHILD=1", "FASTP_WANT=", "FASTP_REQUIRE=", "GODEBUG="+setting)
	return c.CombinedOutput()
}

// The mode is noticed when the program starts.
func TestFIPS(t *testing.T) {
	out, err := child("TestStandard|TestInterface", "fips140=on")
	if err != nil && (boring || bytes.HasPrefix(out, []byte("panic: fips140: ")) || errors.Is(err, syscall.ENOEXEC)) {
		t.Skip("this build does not run in the mode: ", err)
	} else if err != nil {
		t.Errorf("%s", out)
	}
}

type lateOpts struct{ calls int }

func (o *lateOpts) HashFunc() crypto.Hash {
	if o.calls++; o.calls > 3 {
		panic("in crypto/ecdsa")
	}
	return crypto.SHA256
}

// crypto/ecdsa works outside the pin, where a panic can be recovered.
func TestPanicsOutsideThePin(t *testing.T) {
	_, private, _ := subjects()[0].keys()
	if !panics(func() { _, _ = private.Sign(nil, random(32), new(lateOpts)) }) ||
		!panics(func() { _, _ = NewPrivateKey(&ecdsa.PrivateKey{PublicKey: ecdsa.PublicKey{Curve: elliptic.P384()}}) }) {
		t.Error("no panic")
	}
}

// Inversions of public numbers stop early: these calls return, although their passes would take minutes to years.
func TestPublicInversionsStop(t *testing.T) {
	eachShape(t, plain, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		rs, _ := private.SignRaw([]byte{1})
		c.n.passes, c.p.passes = math.MaxInt/4, math.MaxInt/4
		defer time.AfterFunc(5*time.Minute, func() { panic("a public inversion does not stop") }).Stop()
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		kept, _ := c.newPublicKey(&key.PublicKey, c.public)
		if !public.VerifyRaw([]byte{1}, rs) || !once.VerifyRaw([]byte{1}, rs) || !kept.VerifyRaw([]byte{1}, rs) {
			t.Error("a valid signature is refused")
		}
	})
}

// After each pass, inverse has the f of the rule of TestDivsteps from (−1 − t, −f, g) = (0, m, x), for which the number
// of steps is proved. Its result z shows f: z·x ≡ ±f·scale, with the sign of bit 1.
func TestInversionSteps(t *testing.T) {
	for _, m := range []*big.Int{elliptic.P384().Params().N, elliptic.P521().Params().P} {
		md := newModulus(m, big.NewInt(1))
		for turn := range 40 {
			if turn == 20 && runtime.GOARCH == "arm64" && len(configs521) > 1 { // the unit follows the same rule
				md.useUnits("")
			}
			x, _ := rand.Int(rand.Reader, m)
			w, f, g, c := wordsOf(x), new(big.Int).Set(m), new(big.Int).Set(x), 0
			for md.passes = 1; md.passes < 10; md.passes++ {
				for range 60 {
					switch {
					case g.Bit(0) == 0:
						c++
					case c < 0:
						c++
						g.Add(g, f)
					default:
						c, f, g = -c, g, f.Sub(g, f)
					}
					g.Rsh(g, 1)
				}
				want := new(big.Int).Mul(f, big.NewInt(1-2*int64(f.Bit(1)))) // −f·(1 − (−f)&2) for odd f
				if z := md.inverse(&w, false).big(); z.Mul(z, x).Sub(z, want).Mod(z, m).Sign() != 0 {
					t.Fatalf("%x after %d passes", x, md.passes)
				}
			}
		}
	}
}

func TestFold384(t *testing.T) {
	r, one := seeded(t), big.NewInt(1)
	δ := new(big.Int).Sub(new(big.Int).Lsh(one, 384), elliptic.P384().Params().P)
	for i := range uint64(30000) {
		var w words
		for j := range w {
			w[j] = []uint64{0, 1<<64 - 1, r.Uint64()}[r.IntN(3)]
		}
		h3, bias := i%3&1, i%3>>1
		want := words{w[6], w[7], w[8], h3}.big()
		want.Mul(want, δ).Add(want, words{w[0], w[1], w[2], w[3], w[4], w[5]}.big()).Add(want, words{3: bias}.big())
		c, _ := fold384((*[9]uint64)(&w), h3, bias, nil)
		if got := (words{w[0], w[1], w[2], w[3], w[4], w[5], c}); got != wordsOf(want) {
			t.Fatalf("got %x, want %x", got, want)
		}
	}
}

// finish pads messages of all lengths, save refuses other lengths, and stateKnown tries the lengths in use.
func TestFinish(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	g, message := &generator{h: newHash(crypto.SHA512)}, random(128+239)
	g.h.Write(message[:128])
	g.save(&g.pads[0])
	for n := range 240 {
		copy(g.block[:], message[128:128+n])
		if want := sha512.Sum512(message[:128+n]); !bytes.Equal(g.block[:g.finish(&g.pads[0], 0, n)], want[:]) {
			t.Error("length ", n)
		}
	}
	var lengths [2][]int
	noting := func(list *[]int, h savedHash) savedHash {
		same := func(b []byte) ([]byte, error) { return b, nil }
		return otherForm{h, func(b []byte) ([]byte, error) {
			*list = append(*list, int(b[len(b)-2])<<8+int(b[len(b)-1]))
			return b, nil
		}, same}
	}
	stateKnown(func() hash.Hash { return noting(&lengths[0], newHash(crypto.SHA512)) })
	for _, c := range []*curve{p384(), p521()} {
		key, _ := c.parsePrivateKey(bytes.Repeat([]byte{1}, c.size))
		(&generator{h: noting(&lengths[1], newHash(c.hash))}).nonce(new(words), key, new(words), random(32))
	}
	for _, n := range lengths[1] {
		if !slices.Contains(lengths[0], n) {
			t.Error("not tried: ", n)
		}
	}
	g.h = otherForm{g.h, func(b []byte) ([]byte, error) { return b[1:], nil }, nil}
	if !panics(func() { g.save(&g.last) }) {
		t.Error("a short state is saved")
	}
}

// strict is a field that insists on the lengths and overlaps of field.go, and takes workspaces from the pool while they
// are in use.
type strict struct {
	field
	t     *testing.T
	taken func() bool
	lent  func() bool
}

func (f *strict) check(d vec, ok bool, operands ...vec) {
	for _, a := range operands {
		ok = ok && (a == d || a.at+a.n <= d.at || d.at+d.n <= a.at || d.n == 0)
	}
	if !ok {
		f.t.Fatal("operands ", d, operands)
	}
}
func (f *strict) mul(d, a, b vec) { f.check(d, a.n == d.n && d.n%b.n == 0, a, b); f.field.mul(d, a, b) }
func (f *strict) sqr(d, a vec)    { f.check(d, a.n == d.n, a); f.field.sqr(d, a) }
func (f *strict) add(d, a, b vec) { f.check(d, a.n == d.n && b.n == d.n, a, b); f.field.add(d, a, b) }
func (f *strict) sub(d, a, b vec) { f.check(d, a.n == d.n && b.n == d.n, a, b); f.field.sub(d, a, b) }
func (f *strict) mov(d, a vec)    { f.check(d, a.n == d.n || a.n == 1, a); f.field.mov(d, a) }
func (f *strict) pick(x, y vec, t []uint64, d []uint16) {
	f.check(x, x.n == len(d) && y.n == x.n && x != y, y)
	f.field.pick(x, y, t, d)
}
func (f *strict) scan(x, y vec, t []uint64, d []uint16) {
	f.check(x, x.n == len(d) && y.n == x.n && x != y, y)
	f.field.scan(x, y, t, d)
}
func (f *strict) get(i int) words {
	if i == head.at && f.lent() {
		f.t.Fatal("the scratch is in its pool")
	}
	return f.field.get(i)
}
func (f *strict) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	f.check(x, x.n == y.n && x.n == len(order) && x != y && !f.taken(), y)
	return f.field.table(t, x, y, order, secret)
}

func TestOperands(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	for _, s := range subjects() {
		var c *curve
		newField := map[int]func(int) field{384: newField384, 521: newField521}[s.bits]
		use := config{name: s.name[6:], newField: func(n int) field {
			f := &strict{field: newField(n), t: t}
			f.taken = func() bool { return c.public.work.Get().(*work).field == f || c.secret.work.Get().(*work).field == f }
			f.lent = func() bool { return c.scratch.Get() == f }
			return f
		}}
		c = newCurve(s.Curve, s.ecdh, s.hash, []config{use})
		key, private, public := subject{curve: c}.keys()
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		dh, _ := key.PublicKey.ECDH()
		for _, peer := range []*Peer{c.newPeer(dh, c.secret), c.newPeer(dh, c.secretOnce)} {
			_, _ = private.ECDHWith(peer)
		}
		for _, s := range []*shape{c.public, c.secret} {
			for m, table := range s.base().tables {
				if entries := max(1<<(s.first(m+1)-s.first(m)-1), 4); len(table) != 2*entries*c.p.size || len(s.base().tables) != s.count {
					t.Error("tables of other sizes")
				}
			}
		}
		rs, _ := private.signWith(c.secret.work.New().(*work), c.secret.base(), &c.rr, &words{1}, make([]byte, 2*c.size))
		if !public.VerifyRaw([]byte{1}, rs) || !once.VerifyRaw([]byte{1}, rs) {
			t.Error(s.name)
		}
	}
}

// What serves speed alone: long runs start on cache lines, and public entries are touched before they are read.
func TestTouchAndTake(t *testing.T) {
	f := frame{nil, 1}
	if got := [4]vec{f.take(7), f.take(8), f.take(1), f.take(8)}; got != [4]vec{{1, 7}, {8, 8}, {16, 1}, {24, 8}} {
		t.Error(got)
	}
	table := make([]uint64, 60)
	for i := range table {
		table[i] = 1 << i
	}
	if got := touch(table, []uint16{3, 8}, 12); got != 1<<12|1<<18|1<<23|1<<48|1<<54|1<<59 {
		t.Errorf("%x", got)
	}
	each(t, func(t *testing.T, c subject) {
		g, w, want := c.public.base(), c.public.work.New().(*work), uint64(0)
		u, v := c.rr, c.half
		if sum(w, side{g, &u}, side{g, &v}); u != (words{}) || v != (words{}) {
			t.Error("the signs are not cleared")
		}
		for i := range 2 * g.count {
			want += touch(g.tables[i%g.count], w.digits[i*g.columns:][:g.columns], len(g.tables[0])>>(g.first(1)-1))
		}
		if w.touched != want {
			t.Error("touched")
		}
	})
}

// The group law holds for shapes that are not in use: other numbers of rows and numbers of teeth.
func TestOtherShapes(t *testing.T) {
	if standard {
		t.Skip("other code")
	}
	was := shapes["P-384/go"]
	defer func() { shapes["P-384/go"] = was }()
	for _, d := range []dimensions{{12, 4}, {8, 8}, {5, 8}, {7, 7}, {6, 11}, {64, 1}, {39, 2}} {
		s := was
		s.public, s.secret = d, d
		shapes["P-384/go"] = s
		c := newCurve(p384().Curve, p384().ecdh, p384().hash, configs384[:1])
		key, private, public := subject{curve: c}.keys()
		dh, _ := key.ECDH()
		want, _ := dh.ECDH(dh.PublicKey())
		rs, _ := private.SignRaw([]byte{1})
		public.q = nil // no fallback
		if !public.VerifyRaw([]byte{1}, rs) {
			t.Error(d, ": verification")
		}
		if got, _ := private.ECDHWith(c.newPeer(dh.PublicKey(), c.secret)); !bytes.Equal(got, want) || !bytes.Equal(private.makePoint(), dh.PublicKey().Bytes()) {
			t.Error(d)
		}
	}
}

// A signature of the wrong length is refused before tables are made, and the error for a point is that of crypto/ecdsa.
func TestEarlyRefusals(t *testing.T) {
	if VerifyRaw(&ecdsa.PublicKey{Curve: elliptic.P384()}, make([]byte, 48), nil) { // would panic later
		t.Error("taken")
	}
	key, _, _ := subjects()[0].keys()
	key.Y = key.X
	_, want := key.Bytes()
	if _, err := NewPrivateKey(key); err == nil || err.Error() != want.Error() {
		t.Error(err)
	}
}

// The last step of inverse takes d up to 30m in size, of its range |d| < 32m, and the sizes suit moduli of all lengths.
func TestInversionRange(t *testing.T) {
	for k := int64(-120); k <= 120; k++ {
		md := newModulus(big.NewInt(5), big.NewInt(1))
		md.start[0] = (md.start[0] ^ veil + 5*k) ^ veil
		for x := uint64(1); x < 10; x++ {
			if x == 5 && runtime.GOARCH == "arm64" && len(configs521) > 1 {
				md.useUnits("")
			}
			if z := md.inverse(&words{x % 5}, false); x != 5 && z[0]*x%5 != 1 || z[0] >= 5 {
				t.Error(k, x)
			}
		}
	}
	for b := 3; b <= 521; b++ {
		m := new(big.Int).Lsh(big.NewInt(1), uint(b-1))
		md := newModulus(m.SetBit(m, 0, 1), big.NewInt(1))
		if over := 56*60*md.passes - (129*b - 110); (md.size*64-b)/64 != 0 || md.size*64 < b || md.count != (b+6)/60+1 || over < 0 || over >= 56*60 {
			t.Error(b, " bits")
		}
	}
}

// The same scalar on the other curve is another key.
func TestEqualAcrossCurves(t *testing.T) {
	a, _ := p384().parsePrivateKey(append(make([]byte, 47), 5))
	b, _ := p521().parsePrivateKey(append(make([]byte, 65), 5))
	if a.Equal(b) || b.Equal(a) || !a.Equal(a) {
		t.Error("wrong")
	}
}

// Keys in bytes are refused as crypto/ecdh refuses them: lengths, forms, coordinates of p or more, points off the curve.
func TestKeyBytes(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		_, private, _ := c.keys()
		params, q := c.Params(), private.PublicKeyBytes()
		small := func(from *big.Int) (x, y *big.Int) { // the point with the next x
			for x = from; y == nil; {
				y = new(big.Int).Exp(x.Add(x, big.NewInt(1)), big.NewInt(3), nil)
				y = y.ModSqrt(y.Sub(y, new(big.Int).Mul(x, big.NewInt(3))).Add(y, params.B).Mod(y, params.P), params.P)
			}
			return x, y
		}
		x, y := small(big.NewInt(-1))
		keys := [][]byte{q, nil, {0}, {4}, q[:len(q)-1], append(q[:len(q):len(q)], 0), q[:1+c.size], c.sec1(x, y),
			c.sec1(new(big.Int).Add(x, params.P), y), c.sec1(params.P, params.P), c.sec1(new(big.Int), new(big.Int)), c.sec1(y, x)}
		// Points with y = 1, to which p can be added, and p − 1, which is n or more. The same for x.
		at1, _ := new(big.Int).SetString(map[int]string{384: "2261b2bf605c22f2f3aef6338719b2c486388ad5240719a5257315969ef01ba27f0a104c89704773a81fdabee6ab5c78", 521: "d9cb7a32dab342f863edb340f3ea61ddf833e755ce66bb1a918a42714ba05bcdf4ff10994f616a9d80cd0b48b326e3a8a2a8f5634d824875b6e71fb7cddd7b5018"}[c.bits], 16)
		large, y2 := small(new(big.Int).Set(params.N))
		keys = append(keys, c.sec1(at1, big.NewInt(1)), c.sec1(at1, new(big.Int).Add(params.P, big.NewInt(1))),
			c.sec1(at1, new(big.Int).Sub(params.P, big.NewInt(1))), c.sec1(large, y2))
		for i := range 8 * len(q) {
			keys = append(keys, bytes.Clone(q))
			keys[len(keys)-1][i/8] ^= 1 << (i % 8)
		}
		rs, _ := private.SignRaw([]byte{1})
		for _, key := range keys {
			_, want := c.ecdh.NewPublicKey(key)
			once := &PublicKey{c: c.curve, q: key, shape: c.publicOnce}
			if _, err := private.ECDHBytes(key); (err == nil) != (want == nil) || errors.Is(err, errZero) || once.VerifyRaw([]byte{1}, rs) != bytes.Equal(key, q) ||
				VerifyBytes(c.Curve, key, []byte{1}, rs) != bytes.Equal(key, q) {
				t.Errorf("%x: %v", key, err)
			}
		}
		if _, err := c.ecdh.NewPublicKey(c.sec1(at1, big.NewInt(1))); err != nil || !panics(func() { c.newComb(c.secret, keys[len(keys)-1], nil) }) {
			t.Error("tables of a point off the curve")
		}
		if VerifyBytes(elliptic.P256(), q, []byte{1}, rs) {
			t.Error("P-256")
		}
		if q[1]++; bytes.Equal(q, private.PublicKeyBytes()) {
			t.Error("no copy")
		}
	})
}

// raw and toDER agree with encoding/asn1, on signatures of all lengths and on small changes to them.
func TestDER(t *testing.T) {
	short := append([]byte{2, 62}, bytes.Repeat([]byte{1}, 62)...)
	if len(raw(66, slices.Concat([]byte{0x30, 0x80}, short, short))) > 0 || len(raw(66, slices.Concat([]byte{0x30, 0x81, 0x80}, short, short))) == 0 {
		t.Error("a content of 128 bytes")
	}
	odd := append([]byte{2, 61}, short[3:]...)
	if len(raw(66, slices.Concat([]byte{0x30, 0x81, 127}, short, odd))) > 0 || len(raw(66, slices.Concat([]byte{0x30, 127}, short, odd))) == 0 {
		t.Error("a content of 127 bytes")
	}
	if len(raw(48, []byte{0x30, 2, 1, 5})) > 0 { // from its second byte on, this reads as an integer
		t.Error("a sequence without integers")
	}
	r := seeded(t)
	for range 20000 {
		size := []int{48, 66}[r.IntN(2)]
		rs := random(2 * size)
		clear(rs[:r.IntN(size+1)*r.IntN(2)])
		clear(rs[size:][:r.IntN(size+1)*r.IntN(2)])
		var sig struct{ R, S *big.Int }
		sig.R, sig.S = new(big.Int).SetBytes(rs[:size]), new(big.Int).SetBytes(rs[size:])
		der, _ := asn1.Marshal(sig)
		if !bytes.Equal(toDER(rs), der) || !bytes.Equal(raw(size, der), rs) {
			t.Fatalf("%x", rs)
		}
		switch i := r.IntN(len(der)); r.IntN(4) {
		case 0:
			der[i] = []byte{0, 1, 2, 0x30, 0x7f, 0x80, 0x81, 0x82, der[i] + 1, der[i] - 1}[r.IntN(10)]
		case 1:
			der = slices.Insert(der, i, []byte{0, 0x81, 0xff}[r.IntN(3)])
			der[1+int(der[1]>>7)] += byte(r.IntN(2))
		case 2:
			der = slices.Delete(der, i, i+1)
		case 3:
			der = der[:i]
		}
		_, err := asn1.Unmarshal(der, &sig)
		again, _ := asn1.Marshal(sig)
		want := err == nil && bytes.Equal(again, der) && sig.R.Sign() >= 0 && sig.S.Sign() >= 0 && max(sig.R.BitLen(), sig.S.BitLen()) <= 8*size
		if got := raw(size, der); (len(got) > 0) != want || want && !bytes.Equal(toDER(got), der) {
			t.Fatalf("%x", der)
		}
	}
}

// Calls with secrets need no public shape.
func TestSecretShapes(t *testing.T) {
	each(t, func(_ *testing.T, c subject) {
		own := *c.curve
		own.public, own.publicOnce = nil, nil
		k, _ := own.generateKey()
		dh, _ := k.PublicKey().ECDH()
		_, _ = k.SignRaw([]byte{1})
		_, _ = k.ECDH(dh)
		_, _ = k.ECDHWith(own.newPeer(dh, own.secret))
		k.makePoint()
	})
}

// Kept tables take the fields that a config has for them, and a point seen once takes the plain one.
func TestFieldsOfShapes(t *testing.T) {
	if standard {
		t.Skip("no workspaces")
	}
	var made string
	named := func(name string) func(int) field {
		return func(capacity int) field { made = name; return newField521(capacity) }
	}
	c := newCurve(elliptic.P521(), ecdh.P521(), crypto.SHA512,
		[]config{{name: "go", newField: named("plain"), public: named("public"), secret: named("secret")}})
	for s, want := range map[*shape]string{c.public: "public", c.secret: "secret", c.publicOnce: "plain", c.secretOnce: "plain"} {
		if s.work.New(); made != want {
			t.Error(made, " for ", want)
		}
	}
}

// chained is a field with chains that counts their calls, and checks the room around the columns of join.
type chained struct {
	field
	t     *testing.T
	calls *[2]int
}

func (f chained) double(state vec, n int) { f.calls[0]++; frame{f.field, 0}.double(state, n) }

func (f chained) join(r, xs, ys, scratch vec) {
	for _, e := range []int{xs.at - 1, ys.at + ys.n} {
		for _, v := range []vec{zero, one, head, r, xs, ys, scratch} {
			if v.at <= e && e < v.at+v.n || scratch.n != 24 {
				f.t.Error("join has no room at ", e)
			}
		}
		f.set(e, words{9})
	}
	if scratch.at < ys.at+ys.n+2 {
		f.t.Error("the scratch lies within two elements behind ys")
	}
	f.calls[1]++
	frame{f.field, scratch.at}.steps(r, xs, ys)
}

// Sums go through the chains of a field, and all four parts of their results are right.
func TestSums(t *testing.T) {
	eachShape(t, plain, func(t *testing.T, c subject) {
		key, private, public := c.keys()
		q, n := private.PublicKeyBytes(), c.Params().N
		dh, _ := key.PublicKey.ECDH()
		a, _ := rand.Int(rand.Reader, n)
		b, _ := rand.Int(rand.Reader, n)
		for i, s := range c.shapes() {
			w, calls := s.work.New().(*work), [2]int{}
			w.field = chained{w.field, t, &calls}
			u, v, g := wordsOf(a), wordsOf(b), c.public.base()
			want := new(big.Int).Mul(a, key.D) // half the logarithm of the result
			var x, y, z vec
			switch {
			case s == c.public:
				u.add(&u, &s.offset)
				v.add(&v, &s.started)
				x, y, z = sum(w, side{g, &v}, side{public.comb, &u})
			case s == c.secret:
				u.add(&u, &s.started)
				x, y, z = sum(w, side{c.newPeer(dh, s).comb, &u}, side{})
			case s.secret:
				u.add(&u, &s.started)
				c.seen(w, q, &c.half)
				x, y, z = sum(w, side{&w.once, &u}, side{})
			default:
				u.add(&u, &s.started)
				v.add(&v, &g.offset)
				c.seen(w, q, &c.half)
				x, y, z = sumOnce(w, side{&w.once, &u}, side{g, &v})
			}
			if !s.secret {
				want.Add(want, b)
			}
			point, _ := c.ecdh.NewPrivateKey(c.bytes(want.Mod(want.Lsh(want, 1), n)))
			c.affine(w.field, x, y, z, true)
			wx, wy := w.get(x.at), w.get(y.at)
			wy.halve(&c.p.m)
			if !bytes.Equal(c.sec1(wx.big(), wy.big()), point.PublicKey().Bytes()) || calls != [4][2]int{{0, 1}, {0, 1}, {6, 2}, {6, 1}}[i] {
				t.Error("shape ", i, ", calls of double and join ", calls)
			}
		}
	})
}

// Public inversions stop early in the units too.
func TestUnitsStop(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		md := *c.n
		want := md.inverse(&c.half, false)
		if md.units && runtime.GOARCH == "amd64" {
			if md.negated = (limbs{}); md.inverse(&c.half, false) != want { // which the units do not read
				t.Error("the units are not used")
			}
		}
		md.passes = math.MaxInt / 4
		defer time.AfterFunc(5*time.Minute, func() { panic("a public inversion does not stop") }).Stop()
		if md.inverse(&c.half, true) != want {
			t.Error("another result")
		}
	})
}
