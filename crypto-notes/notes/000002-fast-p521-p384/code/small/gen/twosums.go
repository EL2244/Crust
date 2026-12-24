package main

import (
	"fmt"
	"math/big"
	"strings"
)

// Products for the fields in SVE2 (chapter 10). A column C, a sum of products of signed limbs,
// does not fit a word. It is summed twice: modulo 2^64, to L, and over 2^s with each term rounded, to H. Then
// C = 2^s·H + r, where r is a sum of rounding errors. If r fits a word, it is L − 2^s·H modulo 2^64.
//
// For a term x·y, x is first moved up to x' = x·2^k. In lanes sqrdmlah adds ⌊(2x'·y + 2^63)/2^64⌋ = ⌊x·y/2^s + 1/2⌋ for
// s = 63 − k, with an error in [−2^(s−1), 2^(s−1)). In words smulh gives ⌊x'·y/2^64⌋ = ⌊x·y/2^s⌋ for s = 64 − k, with an
// error in [0, 2^s).
//
// The same text serves two products side by side in the lanes of vector registers, and one in general registers. The
// values made here have extents, and the generator stops if one that has to fit a word might not.

// An extent holds an integer. Without ends it stands for a value that counts modulo 2^64 only.
type extent struct{ lo, hi *big.Int }

func between(lo, hi int64) extent { return extent{big.NewInt(lo), big.NewInt(hi)} }

func (a extent) plus(b extent) extent {
	if a.lo == nil || b.lo == nil {
		return extent{}
	}
	return extent{new(big.Int).Add(a.lo, b.lo), new(big.Int).Add(a.hi, b.hi)}
}

func (a extent) negated() extent {
	if a.lo == nil {
		return a
	}
	return extent{new(big.Int).Neg(a.hi), new(big.Int).Neg(a.lo)}
}

func (a extent) times(b extent) extent {
	corner := func(x, y *big.Int) extent { z := new(big.Int).Mul(x, y); return extent{z, z} }
	return corner(a.lo, b.lo).or(corner(a.lo, b.hi)).or(corner(a.hi, b.lo)).or(corner(a.hi, b.hi))
}

// or holds both.
func (a extent) or(b extent) extent {
	if a.lo == nil || b.lo == nil {
		return extent{}
	}
	if b.lo.Cmp(a.lo) < 0 {
		a.lo = b.lo
	}
	if b.hi.Cmp(a.hi) > 0 {
		a.hi = b.hi
	}
	return a
}

// up multiplies by 2^n, and down divides by it and rounds down.
func (a extent) up(n int) extent {
	if a.lo == nil {
		return a
	}
	return extent{new(big.Int).Lsh(a.lo, uint(n)), new(big.Int).Lsh(a.hi, uint(n))}
}

func (a extent) down(n int) extent {
	return extent{new(big.Int).Rsh(a.lo, uint(n)), new(big.Int).Rsh(a.hi, uint(n))}
}

// within stops the generator unless a lies in b.
func (a extent) within(b extent) extent {
	if a.lo == nil || a.lo.Cmp(b.lo) < 0 || a.hi.Cmp(b.hi) > 0 {
		panic(fmt.Sprintf("[%#x, %#x] is not within [%#x, %#x]", a.lo, a.hi, b.lo, b.hi))
	}
	return a
}

// fits stops the generator unless a fits a signed word. −2^63 is left out: its square saturates sqrdmulh.
func (a extent) fits() extent { return a.within(between(-1<<63+1, 1<<63-1)) }

// oneIf is 1 if the condition holds, and else 0.
func oneIf(condition bool) int {
	if condition {
		return 1
	}
	return 0
}

// A side writes arithmetic on the two lanes of vector registers, or on general registers.
type side struct {
	*plan
	vector bool
	made   map[int64]*planned      // constants
	ring   func([]*planned) factor // parks in another way
}

func (p *plan) sides() (lanes, words *side) {
	return &side{p, true, map[int64]*planned{}, nil}, &side{p, false, map[int64]*planned{}, nil}
}

// two writes an instruction with two operands. A result with an extent has to fit a word.
func (s *side) two(name string, r extent, a, b *planned) *planned {
	if r.lo != nil {
		r.fits()
	}
	if s.vector {
		return s.op(pipeVector, true, r, name+" v@.2d, v@.2d, v@.2d", a, b)
	}
	return s.op(pipeWord, false, r, name+" x@, x@, x@", a, b)
}

func (s *side) add(a, b *planned) *planned {
	if x := s.two("add", a.plus(b.extent), a, b); a == b {
		return x.after("2@", a)
	} else {
		return x.after("@+@", a, b)
	}
}

func (s *side) sub(a, b *planned) *planned {
	return s.two("sub", a.plus(b.negated()), a, b).after("@−@", a, b)
}

func (s *side) neg(a *planned) *planned {
	if s.vector {
		return s.op(pipeVector, true, a.fits().negated(), "neg v@.2d, v@.2d", a).after("−@", a)
	}
	return s.op(pipeWord, false, a.fits().negated(), "neg x@, x@", a).after("−@", a)
}

// shl returns a·2^n, which has to fit a word.
func (s *side) shl(a *planned, n int) *planned {
	x := s.wrapUp(a, n)
	x.extent = a.up(n).fits()
	if n <= 2 {
		x.after(fmt.Sprint(1<<n, "@"), a)
	}
	return x
}

// wrapUp returns a·2^n modulo 2^64.
func (s *side) wrapUp(a *planned, n int) *planned {
	if s.vector {
		return s.op(pipeShift, true, extent{}, fmt.Sprintf("shl v@.2d, v@.2d, #%d", n), a)
	}
	return s.op(pipeWord, false, extent{}, fmt.Sprintf("lsl x@, x@, #%d", n), a)
}

// addUp returns a + b·2^n for n ≤ 3 in lanes, where adr is such a sum and touches no memory.
func (s *side) addUp(a, b *planned, n int) *planned {
	r, name := a.plus(b.up(n)).fits(), fmt.Sprint("@+", 1<<n, "@")
	switch {
	case n == 0:
		return s.add(a, b)
	case s.vector && s.neon:
		return s.add(a, s.shl(b, n))
	case s.vector && n > 3:
		panic("adr shifts by three at most")
	case s.vector:
		return s.op(pipeVector, true, r, fmt.Sprintf("adr z@.d, [z@.d, z@.d, lsl #%d]", n), a, b).after(name, a, b)
	}
	return s.op(pipeWord, false, r, fmt.Sprintf("add x@, x@, x@, lsl #%d", n), a, b).after(name, a, b)
}

// addDown returns a + ⌊b/2^n⌋.
func (s *side) addDown(a, b *planned, n int) *planned {
	r := a.plus(b.fits().down(n)).fits()
	var x *planned
	if s.vector {
		x = s.change(pipeShiftAdd, r, fmt.Sprintf("ssra v@.2d, v@.2d, #%d", n), a, b)
	} else {
		x = s.op(pipeMul, false, r, fmt.Sprintf("add x@, x@, x@, asr #%d", n), a, b)
	}
	if a.name == "" {
		return x.says("adds carry of @", b)
	}
	return x.says("@ + carry of @", a, b)
}

// ones is 2^n − 1 in both lanes, and power is 2^n on either side.
func (s *side) ones(n int) *planned {
	return s.constant(1<<n-1, func(r extent) *planned {
		all := s.op(pipeVector, true, between(-1, -1), "movi v@.2d, #0xffffffffffffffff")
		return s.op(pipeShift, true, r, fmt.Sprintf("ushr v@.2d, v@.2d, #%d", 64-n), all).called("mask%d", n)
	})
}

func (s *side) power(n int) *planned {
	return s.constant(1<<n, func(r extent) *planned {
		if s.vector {
			return s.shl(s.ones(1), n).called("2^%d", n)
		}
		return s.op(pipeWord, false, r, fmt.Sprintf("mov x@, #%#x", 1<<n)).called("2^%d", n)
	})
}

// number is a constant in a general register whose bits are one run of ones.
func (s *side) number(x int64) *planned {
	return s.constant(x, func(r extent) *planned {
		return s.op(pipeWord, false, r, fmt.Sprintf("mov x@, #%#x", x)).called("%#x", x)
	})
}

// constant makes x once, for all parts.
func (s *side) constant(x int64, make func(extent) *planned) *planned {
	if s.made[x] == nil {
		now := s.now
		s.now = nil
		s.made[x] = make(between(x, x))
		s.now = now
	}
	return s.made[x]
}

// get loads what lies at the offset of the memory, and put stores it. What this plan put there has to lie in r.
func (s *side) get(at int, r extent) *planned {
	x := &planned{extent: r, vector: s.vector}
	s.load(fmt.Sprintf("ldr %s@, [{mem}, #%d]", s.width(), at), []*planned{x}, s.places(at))
	return x
}

func (s *side) put(x *planned, at int) {
	s.store(fmt.Sprintf("str %s@, [{mem}, #%d]", s.width(), at), s.places(at), x)
}

func (s *side) width() string {
	if s.vector {
		return "q"
	}
	return "x"
}

func (s *side) places(at int) []any {
	if at%8 != 0 {
		panic("places are words")
	}
	if s.vector {
		return []any{at, at + 8}
	}
	return []any{at}
}

// A factor hands out its limbs, which may be loaded anew each time.
type factor func(i int) *planned

// park stores values that have to wait in the scratch.
func (s *side) park(x ...*planned) factor {
	if s.ring != nil {
		return s.ring(x)
	}
	cells := make([]cell, len(x))
	for i, v := range x {
		s.store("str "+s.width()+"@, [{mem}, #$]", []any{&cells[i]}, v)
	}
	return func(i int) *planned {
		v := &planned{extent: x[i].extent, vector: s.vector}
		s.load("ldr "+s.width()+"@, [{mem}, #$]", []*planned{v}, []any{&cells[i]})
		return v.called("%s", x[i].name)
	}
}

// twoSums stands for the column C = 2^scale·high + r with low = C modulo 2^64 and r in rest. An empty one is zero.
type twoSums struct {
	low, high *planned
	rest      extent
	scale     int
}

// A raised limb is at hand as it is and moved up. Its products are summed over 2^scale.
type raised struct {
	limb, up *planned
	scale    int
}

// raise moves x up by so many bits.
func (s *side) raise(x *planned, by int) raised {
	return raised{x, s.shl(x, by).after("@↑", x), 64 - by - oneIf(s.vector)}
}

// to says beside the last term which column it goes to, and called names the two sums when they are complete.
func (c twoSums) to(column string) twoSums {
	c.low.by.remark += " to " + column
	c.high.by.remark += " to " + column
	return c
}

func (c twoSums) called(format string, args ...any) twoSums {
	for _, x := range []*planned{c.low, c.high} {
		x.by.remark, _, _ = strings.Cut(x.by.remark, " to ")
	}
	c.low.called("lo("+format+")", args...)
	c.high.called("hi("+format+")", args...)
	return c
}

// term adds x·y to the column.
func (s *side) term(c twoSums, x raised, y *planned) twoSums {
	lo := func(v *planned) *planned { return v.says("@·@", x.limb, y) }
	hi := func(v *planned) *planned { return v.says("@·@", x.up, y) }
	high, rest := x.limb.times(y.fits()).down(x.scale).plus(between(0, 1)).fits(), between(0, 1<<x.scale-1)
	if s.vector {
		rest = between(-1<<(x.scale-1), 1<<(x.scale-1)-1)
	}
	switch {
	case c.low == nil && s.vector:
		return twoSums{lo(s.op(pipeProduct, true, extent{}, "mul z@.d, z@.d, z@.d", x.limb, y)),
			hi(s.op(pipeProduct, true, high, "sqrdmulh z@.d, z@.d, z@.d", x.up, y)), rest, x.scale}
	case c.low == nil:
		return twoSums{lo(s.op(pipeMul, false, extent{}, "mul x@, x@, x@", x.limb, y)),
			hi(s.op(pipeMul, false, high, "smulh x@, x@, x@", x.up, y)), rest, x.scale}
	case c.scale != x.scale:
		panic("scales differ")
	case s.vector:
		sum := high.plus(c.high.extent).fits() // so sqrdmlah does not saturate
		return twoSums{lo(s.change(pipeProduct, extent{}, "mla z@.d, p0/m, z@.d, z@.d", c.low, x.limb, y)),
			hi(s.change(pipeProduct, sum, "sqrdmlah z@.d, z@.d, z@.d", c.high, x.up, y)), rest.plus(c.rest), x.scale}
	}
	low := lo(s.op(pipeMadd, false, extent{}, "madd x@, x@, x@, x@", x.limb, y, c.low))
	sum := s.add(c.high, hi(s.op(pipeMul, false, high, "smulh x@, x@, x@", x.up, y))).says("adds @·@", x.up, y)
	return twoSums{low, sum, rest.plus(c.rest), x.scale}
}

// join and less add and subtract columns of one scale.
func (s *side) join(a, b twoSums) twoSums {
	if a.low == nil {
		return b
	} else if b.low == nil {
		return a
	} else if a.scale != b.scale {
		panic("scales differ")
	}
	return twoSums{s.add(a.low, b.low), s.add(a.high, b.high), a.rest.plus(b.rest), a.scale}
}

func (s *side) less(a, b twoSums) twoSums {
	if a.scale != b.scale {
		panic("scales differ")
	}
	return twoSums{s.sub(a.low, b.low), s.sub(a.high, b.high), a.rest.plus(b.rest.negated()), a.scale}
}

// rest returns the r of the column.
func (s *side) rest(c twoSums) *planned {
	var r *planned
	if s.vector {
		r = s.sub(c.low, s.wrapUp(c.high, c.scale).says("@ moved up", c.high))
	} else {
		r = s.op(pipeMul, false, extent{}, fmt.Sprintf("sub x@, x@, x@, lsl #%d", c.scale), c.low, c.high)
	}
	r.extent = c.rest.fits()
	return r.says("rest from @", c.low)
}
