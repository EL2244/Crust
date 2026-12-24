package main

import (
	"fmt"
	"maps"
	"math/big"
	"math/rand"
	"slices"
)

// A form is an integer that depends on unknowns: a sum of products of at most two of them, over 2^under. Its extent
// holds it. Forms see what cancels, as in Karatsuba's products, which extents alone do not. Of the form lost
// nothing is known.
type form struct {
	extent
	terms        map[[2]int]*big.Int // by the numbers of two unknowns; number 0 is 1; nil for a number, see all
	under        int
	of           *form // it is the bits from to to of this one, moved up
	from, to, up int
}

const noEnd = 1 << 20

var (
	unknowns = []extent{between(1, 1)}
	samples  = []*big.Int{power(0)} // see sample
	random   = rand.New(rand.NewSource(1))
	lows     = map[string]*form{} // x mod 2^k by x and k
	lost     = new(form)
	zero     = small(0)
)

func power(k int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(k)) }
func below(k int) extent   { return extent{new(big.Int), power(k).Sub(power(k), power(0))} }

func large(c *big.Int) *form {
	x := &form{extent: extent{c, c}, to: noEnd}
	x.of = x
	return x
}

// all gives the terms, also of a number.
func (x *form) all() map[[2]int]*big.Int {
	if x.terms == nil && x != lost {
		return map[[2]int]*big.Int{{}: x.lo}
	}
	return x.terms
}

func small(c int64) *form { return large(big.NewInt(c)) }

func anyIn(r extent) *form {
	unknowns, samples = append(unknowns, r), append(samples, new(big.Int).Rand(random, power(600)))
	return made(map[[2]int]*big.Int{{0, len(unknowns) - 1}: big.NewInt(1)}, 0, r)
}

// made drops zeros and common factors, and finds the extent; r holds the form too.
func made(terms map[[2]int]*big.Int, under int, r extent) *form {
	maps.DeleteFunc(terms, func(_ [2]int, c *big.Int) bool { return c.Sign() == 0 })
	common, sum := under, between(0, 0)
	for m, c := range terms {
		common = min(common, int(c.TrailingZeroBits()))
		product := unknowns[m[0]].times(unknowns[m[1]])
		if m[0] == m[1] && product.lo.Sign() < 0 {
			product.lo = new(big.Int)
		}
		sum = sum.plus(product.times(extent{c, c}))
	}
	for m, c := range terms {
		terms[m] = new(big.Int).Rsh(c, uint(common))
	}
	sum = extent{sum.negated().down(under).negated().lo, sum.down(under).hi} // the form is an integer
	if sum.lo.Cmp(r.lo) > 0 {
		r.lo = sum.lo
	}
	if sum.hi.Cmp(r.hi) < 0 {
		r.hi = sum.hi
	}
	x := &form{extent: r, terms: terms, under: under - common, to: noEnd}
	x.of = x
	return x
}

func (x *form) known() bool { return x != lost && x.lo.Cmp(x.hi) == 0 }

// plain says that x is a number, written without unknowns.
func (x *form) plain() bool { return x.known() && len(x.terms) == oneIf(x.terms[[2]int{}] != nil) }

func (x *form) linear() bool {
	for m := range x.terms {
		if m[0] != 0 {
			return false
		}
	}
	return true
}

// scaled returns c·x/2^under, for an integer in r.
func (x *form) scaled(c *big.Int, under int, r extent) *form {
	terms := map[[2]int]*big.Int{}
	for m, d := range x.all() {
		terms[m] = new(big.Int).Mul(c, d)
	}
	return made(terms, x.under+under, r)
}

func (x *form) add(y *form) *form {
	if x == lost || y == lost {
		return lost
	} else if x.plain() && y.plain() {
		return large(new(big.Int).Add(x.lo, y.lo))
	}
	terms, under := map[[2]int]*big.Int{}, max(x.under, y.under)
	for _, z := range []*form{x, y} {
		for m, c := range z.all() {
			c = new(big.Int).Lsh(c, uint(under-z.under))
			if terms[m] != nil {
				c.Add(c, terms[m])
			}
			terms[m] = c
		}
	}
	return made(terms, under, x.plus(y.extent))
}

func (x *form) sub(y *form) *form {
	if x.plain() && y.plain() {
		return large(new(big.Int).Sub(x.lo, y.lo))
	}
	return x.add(y.mul(small(-1)))
}

func (x *form) mul(y *form) *form {
	switch {
	case x == lost || y == lost:
		return lost
	case x.plain() && y.plain():
		return large(new(big.Int).Mul(x.lo, y.lo))
	case y.known():
		return x.scaled(y.lo, 0, x.times(y.extent))
	case x.known():
		return y.mul(x)
	case !x.linear() || !y.linear():
		return lost
	}
	terms := map[[2]int]*big.Int{}
	for m, c := range x.all() {
		for n, d := range y.all() {
			both, e := [2]int{min(m[1], n[1]), max(m[1], n[1])}, new(big.Int).Mul(c, d)
			if terms[both] != nil {
				e.Add(e, terms[both])
			}
			terms[both] = e
		}
	}
	return made(terms, x.under+y.under, x.times(y.extent))
}

// shl returns x·2^k.
func (x *form) shl(k int) *form {
	if x == lost || k == 0 {
		return x
	}
	y := x.mul(large(power(k)))
	y.of, y.from, y.to, y.up = x.of, x.from, x.to, x.up+k
	return y
}

// cutOf has the unknowns that low has made.
type lowPart struct {
	x *form
	k int
}

var cutOf = map[[2]int]lowPart{}

// low returns x mod 2^k, as a new unknown unless the extent tells it.
func (x *form) low(k int) *form {
	if k >= noEnd/2 {
		return x
	} else if k == 0 {
		return zero
	} else if above := x.down(k); above.lo.Cmp(above.hi) == 0 {
		return x.sub(large(above.up(k).lo))
	}
	zeros := k // low bits that all terms lack
	for _, c := range x.all() {
		zeros = min(zeros, int(c.TrailingZeroBits())-x.under)
	}
	if zeros > 0 {
		return x.scaled(power(0), zeros, x.down(zeros)).low(k-zeros).scaled(power(zeros), 0, below(k))
	}
	var left [][2]int // the terms that are not multiples of 2^k
	for m, c := range x.all() {
		if int(c.TrailingZeroBits()) < k+x.under {
			left = append(left, m)
		}
	}
	if len(left) == 1 && x.under == 0 && x.terms[left[0]].Cmp(power(0)) == 0 && cutOf[left[0]].k > k {
		return cutOf[left[0]].x.low(k) // of bytes that were put together
	}
	whole, key, was := x, fmt.Sprint(k, x.under), origin[x]
	if c := x.terms[[2]int{}]; c != nil { // a multiple of 2^k does not count
		x = x.sub(large(new(big.Int).Lsh(new(big.Int).Rsh(c, uint(k+x.under)), uint(k))))
	}
	for _, m := range slices.SortedFunc(maps.Keys(x.all()), func(a, b [2]int) int { return slices.Compare(a[:], b[:]) }) {
		key += fmt.Sprint(m, x.all()[m])
	}
	if lows[key] == nil {
		lows[key] = anyIn(below(k))
		cutOf[[2]int{0, len(unknowns) - 1}] = lowPart{whole, k}
		if n := len(samples) - 1; was != nil {
			samples[n] = was.bits(0, k).sample(carried)
		}
	}
	return lows[key]
}

// bits returns ⌊(x mod 2^to)/2^from⌋. With to = noEnd that is ⌊x/2^from⌋.
func (x *form) bits(from, to int) *form {
	if x == lost && to < noEnd {
		return anyIn(below(to - from))
	} else if x == lost || from == 0 && (to == noEnd || x.lo.Sign() >= 0 && x.hi.BitLen() <= to) {
		return x
	} else if x.plain() && to < noEnd {
		return large(new(big.Int).Rsh(new(big.Int).And(x.lo, below(to).hi), uint(from)))
	} else if x.plain() {
		return large(new(big.Int).Rsh(x.lo, uint(from)))
	}
	r := x.down(from)
	if to < noEnd && (r.lo.Sign() < 0 || r.hi.BitLen() > to-from) {
		r = below(to - from)
	}
	start, end, up := x.from+max(from-x.up, 0), min(x.to, x.from+to-x.up), max(x.up-from, 0)
	if end <= start {
		return zero
	}
	y := x.of.low(end).sub(x.of.low(start)).scaled(power(up), start, r)
	y.of, y.from, y.to, y.up = x.of, start, end, up
	return y
}

// signed is the value of a lane that holds x modulo 2^width. It has to be told by the extent.
func (x *form) signed(width int) *form {
	if x == lost {
		return x
	}
	half := power(width - 1)
	turns := x.plus(extent{half, half}).down(width)
	if turns.lo.Cmp(turns.hi) != 0 {
		panic(fmt.Sprintf("[%#x, %#x] does not fit %d bits", x.lo, x.hi, width))
	} else if turns.lo.Sign() == 0 {
		return x
	}
	return x.sub(large(turns.up(width).lo))
}

// sample is x modulo p at random values of the unknowns, in their extents or not. Forms that are not congruent differ.
func (x *form) sample(p *big.Int) *big.Int {
	sum := new(big.Int)
	for m, c := range x.all() {
		term := new(big.Int).Mul(samples[m[0]], samples[m[1]])
		sum.Add(sum, term.Mul(term, c))
	}
	return sum.Mul(sum, new(big.Int).ModInverse(power(x.under), p)).Mod(sum, p)
}

// divides says whether x is a multiple of the odd number p for all values of the unknowns.
func divides(p *big.Int, x *form) bool {
	for _, c := range x.all() {
		if new(big.Int).Mod(c, p).Sign() != 0 {
			return false
		}
	}
	return x != lost
}
