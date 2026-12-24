//go:build !purego

package fastp

import (
	"bytes"
	"testing"
)

// Classes of limbs, as in planes.go; junk has not been written, or is scratch.
const fresh, loose, raised, junk = 0, 1, 2, 3

// classed is planes that follows the class of each element, and checks what ifma_amd64.go asks of the callers of units.
// The programs of comb.go do not branch on data, so one run shows it for all inputs.
type classed struct {
	*planes
	t     *testing.T
	class *[stride]int
}

func (f classed) need(what string, at, n, most int) {
	for _, c := range f.class[at : at+n] {
		if c > most {
			f.t.Fatalf("%s takes class %d from %d on", what, c, at)
		}
	}
}

func (f classed) give(at, n, class int) {
	for i := range n {
		f.class[at+i] = class
	}
}

// apart fails if the result d overlaps a in part, or zero.
func (f classed) apart(what string, d, n, a, m int) {
	if n > 0 && (d == zero.at || d < a+m && a < d+n && (d != a || m < n && n > lanes)) {
		f.t.Fatalf("%s: %d elements from %d on overlap %d from %d on", what, n, d, m, a)
	}
}

func newClassed(t *testing.T, p *planes) field {
	f, g, u := classed{p, t, new([stride]int)}, &p.units, p.units
	f.give(1, stride-1, junk)
	products := func(unit func(w *space, d, a, b, n, period int, pace uint64), width int) func(w *space, d, a, b, n, period int, pace uint64) {
		return func(w *space, d, a, b, n, period int, pace uint64) {
			f.need("mul", a, n, loose)
			f.need("mul", b, min(n, period), loose)
			f.apart("mul", d, n, a, n)
			f.apart("mul", d, n, b, min(n, period))
			if period != 1 && period%width != 0 && period < n || width == 8 && (n == 0 || n%8 != 0) {
				t.Fatalf("%d products, period %d", n, period)
			}
			unit(w, d, a, b, n, period, pace)
			f.give(d, n, fresh)
		}
	}
	if g.mul = products(u.mul, 4); u.wide != nil {
		g.wide = products(u.wide, 8)
	}
	g.sum = func(w *space, d, a, b, n int, sign uint64) {
		f.need("sum", a, n, raised)
		f.need("sum", b, n, loose)
		f.apart("sum", d, n, a, n)
		f.apart("sum", d, n, b, n)
		u.sum(w, d, a, b, n, sign)
		f.give(d, n, fresh)
	}
	g.move = func(w *space, d, b, n, step int) {
		f.need("move", b, min(n, 1+(n-1)*step), loose)
		f.apart("move", d, n, b, 1+(n-1)*step)
		u.move(w, d, b, n, step)
		old := *f.class
		for i := range n {
			f.class[d+i] = old[b+i*step]
		}
	}
	g.scan = func(w *space, d, a int, digits []uint16, t []uint64) {
		u.scan(w, d, a, digits, t)
		f.give(d, len(digits), fresh)
		f.give(a, len(digits), loose)
	}
	g.double = func(w *space, d, n int, pace uint64) {
		f.need("double", d+4, 4, fresh)
		u.double(w, d, n, pace)
		f.give(d, 4, junk)
		f.give(d+4, 4, raised)
	}
	g.steps = func(w *space, d, a, b, n int, pace uint64) {
		f.need("steps", d+15, 5, fresh)
		f.need("steps", a-1, n+1, fresh)
		f.need("steps", b, n+1, loose)
		u.steps(w, d, a, b, n, pace)
		f.give(d, 15, junk)
		f.give(d+15, 5, fresh)
		f.give(d+17, 1, loose)
	}
	return f
}

func (f classed) set(i int, w words) { f.planes.set(i, w); f.give(i, 1, fresh) }
func (f classed) get(i int) words    { f.need("get", i, 1, loose); return f.planes.get(i) }
func (f classed) clear()             { f.planes.clear(); f.give(1, stride-1, junk) }

func (f classed) table(t []uint64, x, y vec, order []uint16, secret bool) []uint64 {
	if x.at != zero.at { // else it only makes room
		f.need("table", x.at, x.n, fresh)
		f.need("table", y.at, y.n, fresh)
	}
	return f.planes.table(t, x, y, order, secret)
}

func (f classed) pick(x, y vec, t []uint64, digits []uint16) {
	f.planes.pick(x, y, t, digits)
	f.give(x.at, len(digits), fresh)
	f.give(y.at, len(digits), loose)
}

func TestClasses(t *testing.T) {
	if len(configs521) < 3 || standard {
		lacks(t, "ifma", "no AVX-512 IFMA")
	}
	for _, model := range []uint32{0, 0xb00f21} {
		f384, f521, _, _ := ifmaFormats(0, model)
		for _, c := range subjects() {
			if c.name[6:] != "ifma" {
				continue
			}
			f := map[int]*format{384: &f384, 521: &f521}[c.bits]
			portable := map[int]config{384: configs384[0], 521: configs521[0]}[c.bits]
			c.curve = newCurve(c.Curve, c.ecdh, c.hash, []config{portable, {name: "ifma", units: true,
				newField: func(n int) field { return newClassed(t, f.newField(n).(*planes)) }}})
			key, private, kept := c.keys()
			once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
			dh, _ := key.ECDH()
			want, _ := dh.ECDH(dh.PublicKey())
			digest := random(c.hash.Size())
			for range 2 { // the second time in workspaces that come back
				rs, _ := private.SignRaw(digest)
				x, _ := private.ECDHWith(c.newPeer(dh.PublicKey(), c.secret))
				y, _ := private.ECDHWith(c.newPeer(dh.PublicKey(), c.secretOnce))
				if !kept.VerifyRaw(digest, rs) || !once.VerifyRaw(digest, rs) || !bytes.Equal(x, want) || !bytes.Equal(y, want) ||
					!bytes.Equal(private.makePoint(), dh.PublicKey().Bytes()) {
					t.Fatal("wrong results")
				}
			}
		}
	}
}
