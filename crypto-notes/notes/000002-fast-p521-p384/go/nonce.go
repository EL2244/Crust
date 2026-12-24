package fastp

import (
	"bytes"
	"crypto"
	"crypto/sha512"
	"encoding"
	"encoding/binary"
	"hash"
	"runtime"
)

// A generator makes nonces by RFC 6979. It hashes few blocks, allocates nothing and clears its
// memory. It keeps the states after the blocks made from K (FIPS 198-1, section 6; chapter 5).
type generator struct {
	h     savedHash
	data  [8 + 168]byte // starts on a word boundary, as block does; the 8 are room for curve.start
	block [8 + 256]byte
	pads  [2]state // inner and outer
	last  state
	k, v  [64]byte
	spare uint64 // for drain
	// slowly is set for a nonce without random bytes, except on Intel's cores (frame_amd64.go).
	slowly bool
}

type savedHash interface {
	hash.Hash
	encoding.BinaryAppender
	encoding.BinaryUnmarshaler
}

// newHash does not go through crypto.RegisterHash, which a program can redirect.
func newHash(h crypto.Hash) savedHash {
	if h == crypto.SHA384 {
		return sha512.New384().(savedHash)
	}
	return sha512.New().(savedHash)
}

// A state is what SHA-384 and SHA-512 write in AppendBinary. Bytes 4 to 67 are the chaining value.
type state [204]byte

// Go does not promise that form. If it changes, the standard library does all the work, and the panics below are
// reached by stateKnown alone.
func init() { standard = standard || !stateKnown(sha512.New384) || !stateKnown(sha512.New) }

// stateKnown says whether a hash function saves its state in that form after a block, as in setKey, and goes on from it
// in another instance over one block and over two.
func stateKnown(fresh func() hash.Hash) (known bool) {
	defer func() { _ = recover() }()
	for _, n := range []int{0, 128} {
		g := &generator{h: fresh().(savedHash)}
		g.h.Write(g.block[:128])
		g.save(&g.pads[0])
		g.h.Write(g.block[:n])
		want := g.h.Sum(nil)
		if g.h = fresh().(savedHash); !bytes.Equal(g.block[:g.finish(&g.pads[0], 0, n)], want) {
			return false
		}
	}
	return true
}

func (g *generator) save(s *state) {
	if b, err := g.h.AppendBinary(s[:0]); err != nil || len(b) != len(s) {
		panic("fastp: the state of the hash function has changed its form")
	}
}

func (g *generator) load(s *state) {
	if g.h.UnmarshalBinary(s[:]) != nil {
		panic("fastp: the state of the hash function has changed its form")
	}
}

func (g *generator) drain() {
	if g.slowly {
		drainSlowly(&g.spare)
		drainSlowly(&g.spare)
		drainSlowly(&g.spare)
		return
	}
	drain(&g.spare)
}

var intel bool // set in cpu_amd64.go

// drainMore drains unless the core is Intel's.
func (g *generator) drainMore() {
	if !intel {
		g.drain()
	}
}

// setKey makes k the key of HMAC.
func (g *generator) setKey() {
	for i, pad := range [2]uint64{0x3636363636363636, 0x5c5c5c5c5c5c5c5c} {
		block := (*[128]byte)(g.pads[i][:])
		g.h.Reset()
		xorPad(block, &g.k, pad)
		g.h.Write(block[:])
		g.drain()
		g.save(&g.pads[i])
		g.drain()
	}
}

// xorPad sets block to k, filled up with zeros, XOR pad in each word.
func xorPad(block *[128]byte, k *[64]byte, pad uint64) {
	for j := 0; j < 64; j += 8 {
		binary.LittleEndian.PutUint64(block[64+j:], pad)
		binary.LittleEndian.PutUint64(block[j:], binary.LittleEndian.Uint64(k[j:])^pad)
	}
}

// finish hashes on from s, which has taken a block, over n bytes of block from at on. It puts the hash value at the
// start of block and returns its size. It pads for itself, so that the hash function buffers nothing, on which wipe
// relies.
func (g *generator) finish(s *state, at, n int) int {
	bits := 8 * (128 + n) // below 2^16
	m := g.block[at:][:(n+17+127)&^127]
	clear(m[n:])
	m[n], m[len(m)-2], m[len(m)-1] = 0x80, byte(bits>>8), byte(bits)
	g.load(s)
	g.drainMore()
	g.h.Write(m)
	g.drain()
	g.save(&g.last)
	g.drainMore()
	return copy(g.block[:], g.last[4:4+g.h.Size()])
}

// mac writes the HMAC of a and b to sum. It lays them out in block from at on.
func (g *generator) mac(sum *[64]byte, at int, a, b []byte) {
	n := copy(g.block[at:], a)
	n = g.finish(&g.pads[0], at, n+copy(g.block[at+n:], b))
	copy(sum[:], g.block[:g.finish(&g.pads[1], 0, n)])
	g.drain()
}

// start is where the input of HMAC starts. Below the first bytes of the digest in a word, the last bytes of the key would
// be the low part of an address that the digest chooses (secrets.go). So the key ends with a word. On P-521 that leaves
// its top bit alone in bits 48 to 55 of another word, which are zero in an address. Apple's prefetcher ignores the top
// byte of a word, so on arm64 the key ends a byte earlier. That of Granite Rapids reads it.
func (c *curve) start() int {
	if runtime.GOARCH == "arm64" && c.bits == 521 {
		return 4
	}
	return -(1 + c.size) & 7
}

// derive writes the first candidate of section 3.2 for the digest e, with up to 32 further bytes as in section 3.6. A
// result by value would stay where the dump after a fatal signal prints the arguments of signWith.
func (g *generator) derive(nonce *words, key *PrivateKey, e *words, further []byte) {
	c := key.c
	size, v := c.size, g.v[:g.h.Size()]
	at := c.start()
	data := g.data[at:][:1+2*size+len(further)]
	nonce.setLimbs(&key.x).fillBytes(data[1 : 1+size]) // nonce serves as scratch
	g.drain()
	e.fillBytes(data[1+size : 1+2*size])
	copy(data[1+2*size:], further)
	for i := range v {
		v[i] = 1
	}
	g.pads = c.first
	for b := range byte(2) { // steps d and e, f and g
		data[0] = b
		g.mac(&g.k, at, v, data)
		g.setKey()
		g.mac(&g.v, 0, v, nil)
	}
	for t := g.data[:]; len(t) > len(g.data)-size; t = t[copy(t, v):] {
		g.mac(&g.v, 0, v, nil) // step h
	}
	c.leftmost(nonce, g.data[:size])
	g.wipe()
}

func (g *generator) wipe() {
	g.h.Reset() // enough: only whole blocks were written, so h buffers nothing
	*g = generator{h: g.h}
	g.h.Write(g.pads[0][:128]) // zeros, which push the last state out of the registers
	g.h.Reset()
}
