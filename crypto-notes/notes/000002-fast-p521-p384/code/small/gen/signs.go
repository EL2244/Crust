package main

import (
	"math/big"
	"slices"
)

// signs stands for the sums Σ ±2^i over a list of places, which may repeat, in each lane: the multiples of H that a point
// of a comb can be.
type signs [4][]int

func (a signs) and(b signs) (c signs) {
	for l := range c {
		c[l] = slices.Concat(a[l], b[l])
	}
	return c
}

func (a signs) up(n int) (c signs) {
	for l := range c {
		for _, i := range a[l] {
			c[l] = append(c[l], i+n)
		}
	}
	return c
}

// reach says whether some choice of signs gives t. With M the sum of all powers, those with + add up to (t + M)/2. From
// the lowest place up, a choice takes as many powers as leave an even rest.
func reach(places []int, t *big.Int) bool {
	count, sum := map[int]int64{}, new(big.Int).Set(t)
	for _, i := range places {
		count[i]++
		sum.Add(sum, new(big.Int).Lsh(big.NewInt(1), uint(i)))
	}
	if sum.Sign() < 0 || sum.Bit(0) == 1 {
		return false
	}
	rests := []*big.Int{sum.Rsh(sum, 1)}
	for i := range slices.Max(places) + 1 {
		var next []*big.Int
		for _, r := range rests {
			for k := int64(r.Bit(0)); k <= count[i]; k += 2 {
				x := new(big.Int).Sub(r, big.NewInt(k))
				if x.Rsh(x, 1); x.Sign() >= 0 && !slices.ContainsFunc(next, func(y *big.Int) bool { return x.Cmp(y) == 0 }) {
					next = append(next, x)
				}
			}
		}
		rests = next
	}
	return slices.ContainsFunc(rests, func(r *big.Int) bool { return r.Sign() == 0 })
}

// reached lists the j·n that sums over the places reach.
func reached(places []int, n *big.Int) (list []*big.Int) {
	most := int64(len(places)) << max(0, slices.Max(places)+1-n.BitLen()+1)
	for j := -most; j <= most; j++ {
		if t := new(big.Int).Mul(n, big.NewInt(j)); reach(places, t) {
			list = append(list, t)
		}
	}
	return list
}

// neverZero stops the generator if the point can be zero. For a.and(b) that covers a + b and a − b.
func (a signs) neverZero(n *big.Int) {
	for _, places := range a {
		require(places == nil || reached(places, n) == nil, "a step can fail")
	}
}

// joins checks a chain that takes S to ±2^up·S ± T, from lane 3 down, where lane 0 has its places as they are. The last sum
// is m, odd and within n of zero, so not a multiple of n. All places differ there, so a difference j·n has one choice of
// signs, and the sum that goes with it has to be out of range.
func (a signs) joins(up int, n *big.Int) {
	s := signs{a[3]}
	for l := 2; l > 0; l-- {
		s.neverZero(n)
		s = s.up(up).and(signs{a[l]})
	}
	s.neverZero(n)
	all := s.up(up).and(signs{a[0]})[0]
	slices.Sort(all)
	for i, at := range all {
		require(i == at, "the places do not tile")
	}
	for _, t := range lastSums(all, a[0], n) {
		require(t.CmpAbs(n) >= 0, "the last addition can fail")
	}
}

// lastSums lists the S + T for which S − T is a multiple of n, where T has the places last, and both all, each once.
func lastSums(all, last []int, n *big.Int) []*big.Int {
	list := reached(all, n)
	for _, t := range list {
		plus := new(big.Int).Lsh(big.NewInt(1), uint(len(all)))
		plus.Add(plus, t).Rsh(plus, 1) // (t + 2^len − 1)/2, t being odd
		for _, at := range last {
			t.Sub(t, new(big.Int).Lsh(big.NewInt(4*int64(plus.Bit(at))-2), uint(at)))
		}
	}
	return list
}
