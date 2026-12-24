//go:build ct && darwin && !purego

package fastp

// What go/marked needs of the inside of the package: the peer's tables, the digits of a key, and a workspace at a chosen address.

import (
	"crypto/ecdh"
	"sync"
	"unsafe"
)

type Marked struct {
	c    *curve
	s    *shape
	once bool // ECDH with a peer seen once; else with a prepared peer
}

func NewMarked(bits int, once bool) *Marked {
	c := p384()
	if bits == 521 {
		c = p521()
	}
	c.secret.base()
	if once {
		return &Marked{c, c.secretOnce, true}
	}
	return &Marked{c, c.secret, false}
}

func (p *Marked) Size() int                { return p.c.size }
func (p *Marked) Key(d []byte) *PrivateKey { k, _ := p.c.parsePrivateKey(d); return k }

// Peer has the tables that a call will use; for a peer seen once, those that the call makes from the same seed.
func (p *Marked) Peer(q *ecdh.PublicKey) *Peer {
	if !p.once {
		return p.c.newPeer(q, p.s)
	}
	w := p.s.work.New().(*work)
	p.c.seen(w, q.Bytes(), new(words).draw())
	return &Peer{p.c, q.Bytes(), &w.once}
}

func (p *Marked) Point(k *PrivateKey) *ecdh.PublicKey {
	q, _ := p.c.ecdh.NewPublicKey(k.point())
	return q
}

// Negated calls f with each word of the negated y-coordinate of entry j of table m, until f returns true. Such a word is
// stored only in calls whose key takes that entry with the sign minus.
func (p *Marked) Negated(q *Peer, f func(m, j int, w uint64) bool) {
	for m, t := range q.comb.tables {
		t = t[len(t)/2:]
		for j := range 1 << (p.s.first(m+1) - p.s.first(m) - 1) {
			var w []uint64
			if p.c.bits == 521 {
				for k := range 9 { // limbs have signs
					w = append(w, -t[j/4*36+4*k+j%4])
				}
			} else {
				var e element384
				for k := range e {
					e[k] = t[j/4*24+4*k+j%4]
				}
				e.negate(^uint64(0))
				w = e[:]
			}
			for _, x := range w {
				if f(m, j, x) {
					return
				}
			}
		}
	}
}

// signs returns the bits from which digits are made.
func (p *Marked) signs(k *PrivateKey) (u words) {
	var x words
	half := p.c.n.mul(x.setLimbs(&k.x), &p.c.half)
	u.add(&half, &p.s.started)
	return u
}

// Picks counts how often k takes entry j of table m, with either sign.
func (p *Marked) Picks(k *PrivateKey, m, j int) (n [2]int) {
	u := p.signs(k)
	d := make([]uint16, p.s.columns)
	p.s.digits(d, &u, m, true)
	for _, g := range d {
		if int(g&0x7fff>>1) == j {
			n[g&1]++
		}
	}
	return
}

// Work lays the elements of a workspace at the address given (144 KiB suffice), and returns their length in bytes.
func (p *Marked) Work(at unsafe.Pointer) (any, int) {
	w := p.s.work.New().(*work)
	switch f := w.field.(type) {
	case *trios:
		*(*trios)(at) = *f
		alive = append(alive, f)
		w.field = (*trios)(at)
		return w, int(unsafe.Sizeof(*f))
	case *words384:
		w.field = &words384{unsafe.Slice((*element384)(at), len(f.field384))}
		return w, 48 * len(f.field384)
	}
	panic("marked: not a field for Apple's cores")
}

var alive []any

// Whole lays the work itself, with its digits, at the address given, and its field 16 KiB behind.
func (p *Marked) Whole(at unsafe.Pointer) any {
	w, _ := p.Work(unsafe.Add(at, 16384))
	alive = append(alive, w, w.(*work).field)
	*(*work)(at) = *w.(*work)
	return (*work)(at)
}

// DigitWord returns a word of four digits of k, without their marks, whose upper half is region (0: any from 3 to 511), or 0.
func (p *Marked) DigitWord(k *PrivateKey, region uint64) (z uint64) {
	u := p.signs(k)
	var d [256]uint16
	c := p.s.columns
	for i := range p.s.count {
		p.s.digits(d[i*c:i*c+c], &u, i, false)
	}
	for i := 0; i+4 <= p.s.count*c; i += 4 {
		v := uint64(d[i]) | uint64(d[i+1])<<16 | uint64(d[i+2])<<32 | uint64(d[i+3])<<48
		if h := v >> 32; h > 2 && h < 512 && (region == 0 || h == region) {
			z = v
		}
	}
	return
}

// Base stands for the generator: Run then makes the public key.
func (p *Marked) Base() *Peer { return &Peer{comb: p.c.secret.base()} }

// Use makes w the workspace of the next calls; Restore undoes that.
func (p *Marked) Use(w any) (old func() any) {
	old = p.s.work.New
	p.s.work = sync.Pool{New: func() any { return w }}
	return
}
func (p *Marked) Restore(old func() any) { p.s.work = sync.Pool{New: old} }

// Run is the public call, which sets DIT, or its multiplication without DIT.
func (p *Marked) Run(dit bool, k *PrivateKey, q *ecdh.PublicKey, kept *Peer) {
	switch {
	case dit && kept.q == nil:
		k.makePoint()
	case dit && p.once:
		k.ECDH(q)
	case dit:
		k.ECDHWith(kept)
	default:
		f, c := p.s.work.Get().(*work), kept.comb
		if p.once {
			p.c.seen(f, q.Bytes(), new(words).draw())
			c = &f.once
		}
		k.times(f, c, nil)
		p.s.work.Put(f)
	}
}

// Tables is the number of tables.
func (p *Marked) Tables() int { return p.s.count }
