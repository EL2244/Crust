//go:build ct

package fastp

// The operations that ctgo times and steps. The Makefile copies this file into a copy of the package. Inputs are described as in ct.h.

import (
	"crypto/ecdh"
	"crypto/rand"
	"time"
	"unsafe"
)

type CTOp struct {
	Curve, Name, Inputs string
	WorkLen             int                   // 0: Run gets the inputs as they are
	Prepare             func(work, in []byte) // not timed; always called on the buffer that Run gets
	Run                 func(out, work []byte) int
}

// held is how a prepared key lies in the work buffer, so that copying bytes over the buffer loads another key.
type held struct {
	key   PrivateKey
	other PrivateKey // api_equal
	peer  *ecdh.PublicKey
	kept  *Peer
	rest  [4 * 66]byte // the inputs
}

var keep []any // what held points to, for the collector

type source struct{ b []byte }

var stream = uint64(time.Now().UnixNano()) | 1

// Read gives the bytes that an operation set, or else new ones at each call, whatever the class.
func (s *source) Read(p []byte) (int, error) {
	if s.b != nil {
		return copy(p, s.b), nil
	}
	for i := range p {
		stream ^= stream << 13
		stream ^= stream >> 7
		stream ^= stream << 17
		p[i] = byte(stream >> 32)
	}
	return len(p), nil
}

var random source

func status(err error) int {
	if err != nil {
		return 1
	}
	return 0
}

// CTLibs lists the configs that this processor runs.
func CTLibs() (names []string) {
	for _, c := range configs384 {
		names = append(names, c.name)
	}
	return names
}

// CTOps makes lib the config that the package's API uses. It is called once.
func CTOps(lib string) (ops []CTOp) {
	rand.Reader, system = &random, "" // GenerateKey treats it as the system's reader
	for i, c := range configs384 {
		if c.name == lib {
			configs384 = configs384[:i+1]
		}
	}
	for i, c := range configs521 {
		if c.name == lib || lib == "words" && c.name == "neon" { // words is a field of P-384
			configs521 = configs521[:i+1]
		}
	}
	for _, c := range []*curve{p384(), p521()} {
		if configs384[len(configs384)-1].name == lib {
			ops = append(ops, c.ctOps()...)
		}
	}
	return ops
}

func heldIn(work []byte) *held { return (*held)(unsafe.Pointer(&work[0])) }

func (c *curve) heldPeer(h *held, at int) {
	q := append([]byte{4}, h.rest[at:at+2*c.size]...)
	h.peer, _ = c.ecdh.NewPublicKey(q)
	keep = append(keep, h.peer)
}

func (c *curve) fixedPeer() *ecdh.PublicKey {
	d := make([]byte, c.size)
	for i := 1; i < len(d); i++ {
		d[i] = byte(37*i + 11)
	}
	k, _ := c.ecdh.NewPrivateKey(d)
	return k.PublicKey()
}

func (c *curve) ctOps() []CTOp {
	name, n, hs := c.Params().Name, c.size, c.hash.Size()
	keyed := func(op, inputs string, run func(out []byte, h *held) int) CTOp {
		return CTOp{name, op, inputs, int(unsafe.Sizeof(held{})), func(work, in []byte) {
			h := heldIn(work)
			copy(h.rest[:], in)
			k, _ := c.parsePrivateKey(in[:n])
			h.key.c, h.key.x, h.key.d = c, k.x, k.d
			*k = PrivateKey{}
			if op == "api_equal" {
				k, _ = c.parsePrivateKey(in[n : 2*n])
				h.other.c, h.other.x, h.other.d = c, k.x, k.d
				*k = PrivateKey{}
			}
			if len(inputs) > 1 && inputs[1] == 'p' {
				c.heldPeer(h, n)
			}
			if op == "api_ecdh_peer_seed" {
				random.b = h.rest[3*n : 4*n]
			}
			if op == "ecdh_peer" || op == "api_ecdh_peer_seed" {
				h.kept = c.newPeer(h.peer, c.secret)
				keep = append(keep, h.kept)
			}
		}, func(out, work []byte) int { return run(out, heldIn(work)) }}
	}
	plain := func(op, inputs string, run func(out, in []byte) int) CTOp { return CTOp{name, op, inputs, 0, nil, run} }
	unit := func(op, inputs string, run func(out, in []byte) int) CTOp { // in the modes that the package's calls set
		return plain(op, inputs, func(out, in []byte) (st int) { secretly(func() {}, func() { st = run(out, in) }); return st })
	}
	fixed := c.fixedPeer()
	peer := c.newPeer(fixed, c.secret)
	put := func(out []byte, w words) int { w.fillBytes(out[:n]); return 0 }
	return []CTOp{
		keyed("sign", "NeE", func(out []byte, h *held) int {
			random.b = h.rest[2*n : 3*n]
			s, err := h.key.SignRaw(h.rest[n : n+hs])
			copy(out, s)
			return status(err)
		}),
		keyed("sign_nil", "Ne", func(out []byte, h *held) int { // Sign without a random source, before the encoding in DER
			s, err := h.key.sign(h.rest[n:n+hs], 0)
			copy(out, s)
			return status(err)
		}),
		keyed("ecdsa_sign", "NNe", func(out []byte, h *held) (st int) { // the nonce is given
			g, e, room := c.secret.base(), c.digest(h.rest[2*n:2*n+hs]), make([]byte, 2*n)
			c.secret.secretly(func(*work) {}, func(f *work) {
				var k words
				s, err := h.key.signWith(f, g, k.setBytes(h.rest[n:2*n]), &e, room)
				copy(out, s)
				st = status(err)
			})
			return st
		}),
		keyed("mul_base", "N", func(out []byte, h *held) int {
			copy(out, h.key.makePoint()[1:])
			return 0
		}),
		keyed("ecdh", "Np", func(out []byte, h *held) int { s, err := h.key.ECDH(h.peer); copy(out, s); return status(err) }),
		keyed("ecdh_fixed", "N", func(out []byte, h *held) int { s, err := h.key.ECDH(fixed); copy(out, s); return status(err) }),
		keyed("ecdh_key", "Np", func(out []byte, h *held) int { s, err := h.key.ECDH(h.peer); copy(out, s); return status(err) }),
		keyed("ecdh_fixed_key", "N", func(out []byte, h *held) int { s, err := h.key.ECDH(fixed); copy(out, s); return status(err) }),
		keyed("ecdh_with", "N", func(out []byte, h *held) int { s, err := h.key.ECDHWith(peer); copy(out, s); return status(err) }),
		keyed("ecdh_peer", "Np", func(out []byte, h *held) int { s, err := h.key.ECDHWith(h.kept); copy(out, s); return status(err) }),
		plain("key_draw", "N", func(out, in []byte) int { // GenerateKey, which makes the public point too; bits above the order's are zero in these inputs
			random.b = in[:n]
			k, err := GenerateKey(c.Curve)
			copy(out, k.PublicKeyBytes()[1:])
			return status(err)
		}),
		unit("sc_inv", "S", func(out, in []byte) int { var x words; return put(out, c.n.inverse(x.setBytes(in[:n]), false)) }),
		unit("fe_inv", "F", func(out, in []byte) int { var x words; return put(out, c.p.inverse(x.setBytes(in[:n]), false)) }),
		unit("scalar_mul", "SS", func(out, in []byte) int {
			var x, y words
			return put(out, c.n.mul(x.setBytes(in[:n]), y.setBytes(in[n:2*n])))
		}),
		// for the taint tools only
		keyed("api_ecdh_seed", "NpE", func(out []byte, h *held) int {
			random.b = h.rest[3*n : 4*n]
			s, err := h.key.ECDH(h.peer)
			copy(out, s)
			return status(err)
		}),
		keyed("api_ecdh_peer_seed", "NpE", func(out []byte, h *held) int { s, err := h.key.ECDHWith(h.kept); copy(out, s); return status(err) }),
		plain("api_new_peer_seed", "E", func(out, in []byte) int {
			random.b = in[:n]
			p, err := NewPeer(fixed)
			keep = append(keep[:0], p)
			out[0] = in[40] // one byte of output, so that the run counts
			return status(err)
		}),
		plain("api_generate_public", "N", func(out, in []byte) int {
			random.b = in[:n]
			k, err := GenerateKey(c.Curve)
			q, _ := k.PublicKey().Bytes()
			copy(out, q)
			return status(err)
		}),
		plain("api_parse_sign_der", "NeE", func(out, in []byte) int {
			k, _ := ParsePrivateKey(c.Curve, in[:n])
			random.b = in[2*n : 3*n]
			s, err := k.Sign(rand.Reader, in[n:n+hs], c.hash)
			copy(out, s)
			return status(err)
		}),
		plain("api_parse_ecdh", "N", func(out, in []byte) int {
			k, _ := ParsePrivateKey(c.Curve, in[:n])
			random.b = nil
			s, err := k.ECDH(fixed)
			copy(out, s)
			return status(err)
		}),
		keyed("api_sign_nil_der", "NE", func(out []byte, h *held) int {
			s, err := h.key.Sign(nil, h.rest[n:n+hs], c.hash)
			copy(out, s)
			return status(err)
		}),
		keyed("api_equal", "NN", func(out []byte, h *held) int {
			same := h.key.Equal(&h.other)
			out[0] = *(*byte)(unsafe.Pointer(&same))
			return 0
		}),
		keyed("api_bytes", "N", func(out []byte, h *held) int { copy(out, h.key.Bytes()); return 0 }),
	}
}
