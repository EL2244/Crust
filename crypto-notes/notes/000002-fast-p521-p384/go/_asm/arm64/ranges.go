package main

import (
	"fmt"
	"math/big"
	"slices"
	"strings"
)

// The check of ranges runs products and carries once more, on values that carry a form: a polynomial of degree two at
// most in numbers of which an interval is known. Sums, differences, shifts to the left and low products hold modulo 2^64
// and just make forms, in which what Karatsuba's cuts and the two sums of a column have in common cancels. An instruction
// that reads a sign checks that the form fits its register. What cuts or rounds makes a new number. The keys of a form are
// indices into numbers. Code that is written has nil forms, and fits refuses one in code that is checked.
//
// The check runs on steps, before registers, and trusts the form written beside each instruction. It also trusts the
// span that given states for a factor marked by ^, which rounds writes as text, and that the unit sum has no more than
// two elements to carry.
type form map[[2]int]*big.Rat

var checking bool

type span struct{ lo, hi *big.Rat }

var numbers = []span{{power(0), power(0)}} // the first is 1

func power(n int) *big.Rat {
	x := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(max(n, -n))))
	if n < 0 {
		x.Inv(x)
	}
	return x
}

func between(lo, hi int64) span { return span{big.NewRat(lo, 1), big.NewRat(hi, 1)} }

func (x span) plus(y span) span {
	return span{new(big.Rat).Add(x.lo, y.lo), new(big.Rat).Add(x.hi, y.hi)}
}

func (x span) times(y span) (z span) {
	for _, p := range [][2]*big.Rat{{x.lo, y.lo}, {x.lo, y.hi}, {x.hi, y.lo}, {x.hi, y.hi}} {
		v := new(big.Rat).Mul(p[0], p[1])
		if z.lo == nil || v.Cmp(z.lo) < 0 {
			z.lo = v
		}
		if z.hi == nil || v.Cmp(z.hi) > 0 {
			z.hi = v
		}
	}
	return z
}

// over returns the span of ⌊x/2^n⌋.
func (x span) over(n int) span {
	floor := func(v *big.Rat) *big.Rat {
		return new(big.Rat).SetInt(new(big.Int).Div(v.Num(), new(big.Int).Lsh(v.Denom(), uint(n))))
	}
	return span{floor(x.lo), floor(x.hi)}
}

func (x span) within(y span, what string) span {
	if x.lo.Cmp(y.lo) < 0 || x.hi.Cmp(y.hi) > 0 {
		panic(fmt.Sprintf("%s: %s to %s is not within %s to %s", what, x.lo.FloatString(0), x.hi.FloatString(0), y.lo.FloatString(0), y.hi.FloatString(0)))
	}
	return x
}

func number(x span) form {
	numbers = append(numbers, x)
	return form{{0, len(numbers) - 1}: power(0)}
}

// plus returns f + c·g. Without a check, forms are nil.
func (f form) plus(c *big.Rat, g form) form {
	if f == nil || g == nil {
		return nil
	}
	return form{}.add(power(0), f, form{{}: power(0)}).add(c, g, form{{}: power(0)})
}

// add adds c·f·g to h, for f and g whose degrees add up to two at most.
func (h form) add(c *big.Rat, f, g form) form {
	if f == nil || g == nil {
		return nil
	}
	for i, x := range f {
		for j, y := range g {
			all, term := slices.Sorted(slices.Values(append(i[:], j[:]...))), new(big.Rat).Mul(x, y)
			if all[1] != 0 {
				panic("a degree above two")
			}
			key := [2]int(all[2:])
			if term.Mul(term, c); h[key] != nil {
				term.Add(term, h[key])
			}
			h[key] = term
		}
	}
	return h
}

// fits returns the span of f, which has to suit so many bits with a sign.
func (f form) fits(bits int, what string) span {
	if f == nil && checking {
		panic(what + ": a value without a form")
	}
	sum := between(0, 0)
	for i, c := range f {
		sum = sum.plus(numbers[i[0]].times(numbers[i[1]]).times(span{c, c}))
	}
	return sum.within(between(-1<<(bits-1), 1<<(bits-1)-1), what)
}

// cut returns a new number for the result of an instruction on f.
func (f form) cut(result func() span) form {
	if f == nil {
		return nil
	}
	return number(result())
}

// limb returns the range of limb k in trios_arm64.go, of any element or of one that is not negated.
func (c curve) limb(k int, fresh bool) span {
	if c.limbs == 9 {
		return between(-1<<(57-k/8)-1<<7, 1<<(57-k/8)+1<<7)
	} else if fresh {
		return between(-1<<44, 1<<48+1<<44)
	}
	return between(-1<<48-1<<44, 1<<48+1<<44)
}

// given returns limbs in the ranges of a sum as a round writes it. Entries of tables, v and y, can be negated.
func (c curve) given(text string) (x []*value) {
	sum := func(k int) span {
		total := between(0, 0)
		for _, term := range strings.Fields(strings.NewReplacer("^", "", "+", " ", "-", " -").Replace(text)) {
			name, by := strings.TrimLeft(term, "-024"), int64(1)
			_, _ = fmt.Sscan(strings.TrimSuffix(term, name)+"\n", &by)
			if term == "-"+name {
				by = -1
			}
			total = total.plus(c.limb(k, name != "v" && name != "y").times(between(by, by)))
		}
		return total
	}
	for k := range c.limbs {
		limb := sum(k)
		if text[0] == '^' && c.limbs == 9 { // 58 bits in all limbs, and twice the carry into the first
			carry := sum((k + 8) % 9).plus(between(1<<57, 1<<57)).over(58)
			if limb = between(-1<<57, 1<<57-1).plus(carry); k == 0 {
				limb = limb.plus(carry)
			}
		}
		x = append(x, &value{form: number(limb)})
	}
	return x
}

// check panics if a round, made in either way, can leave a register or the range of limbs. The round of a run has y in
// all places.
func (c curve) check(r round) {
	heavy, light, addend := strings.Fields(r.heavy), strings.Fields(r.light), strings.Fields(r.addend+" 0 0 0 0")
	square := len(heavy) == 4 && c.sqr != nil
	if len(heavy) == 4 && r.addend != "" || square && light[2] != heavy[2] {
		panic(r.out + ": four takes no addend, and squares the third heavy factor on P-521")
	}
	for i := range heavy {
		for _, neon := range []bool{false, true} {
			s := &stream{pair: i < 2, neon: neon}
			c.leaves(fmt.Sprint(r.out, ", product ", i, ", NEON ", neon), func() []*value {
				if i == 2 && square {
					return c.sqr(s, c.given(heavy[i]))
				}
				return c.mul(s, c.given(heavy[i]), c.given(light[i]), c.given(addend[i]))
			})
		}
	}
	checked = append(checked, r.out)
}

var checked []string // the rounds

// leaves checks the code that unit makes, and that its limbs are in range.
func (c curve) leaves(what string, unit func() []*value) {
	checking = true
	defer func() {
		checking = false
		if r := recover(); r != nil {
			panic(fmt.Sprint("P-", c.name, ", ", what, ": ", r))
		}
	}()
	for k, x := range unit() {
		x.form.fits(64, "result").within(c.limb(k, true), fmt.Sprint("limb ", k))
	}
}
