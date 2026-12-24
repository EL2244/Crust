package main

import (
	"fmt"
	"math/rand"
	"os"
	"slices"
	"strings"
	"testing"
)

var weights = [4]int{35, 20, 1, 8} // of a turn, and of a wait for a sum between calls, for a factor and for a term

// TestFindTurns prints orders for the turns of [k]G on P-521, if TURNS has a seed, a number of tries and weights.
func TestFindTurns(t *testing.T) {
	var seed, tries int
	if n, _ := fmt.Sscan(os.Getenv("TURNS"), &seed, &tries, &weights[0], &weights[1], &weights[2], &weights[3]); n < 2 {
		t.Skip()
	}
	noise := rand.New(rand.NewSource(int64(seed)))
	findTurns = func(m *sheet, called []*entry) []int {
		price := func(order []int) int {
			var list []*entry
			for _, i := range order {
				list = append(list, called[i])
			}
			return m.cost(m.fill(list))
		}
		best := orders[m.name]
		if len(best) != len(called) {
			best = steps(0, 1, len(called))
		}
		least := price(best)
		for k := range tries {
			from, to := noise.Intn(len(best)), noise.Intn(len(best))
			next := slices.Delete(slices.Clone(best), from, from+1)
			next = slices.Insert(next, to, best[from])
			if cost := price(next); cost <= least+noise.Intn(1+12*(tries-k)/tries) {
				best, least = next, cost
			}
		}
		fmt.Println(m.name, strings.Trim(fmt.Sprint(best), "[]"), "#", least)
		return best
	}
	base521A64(&file{print: printA64})
}

// cost counts turns, and what has to wait for the turn before.
func (m *sheet) cost(turns []turn) (cost int) {
	for t, now := range turns {
		cost += weights[0]
		for _, n := range []*entry{now.product, now.sum} {
			for k := 0; n != nil && k < len(n.needs()); k++ {
				x := n.needs()[k]
				cost += weights[1]*oneIf(x.inLine() && !x.ready(t-1, nil)) + weights[2]*oneIf(x.there == t && n.a != nil) + weights[3]*oneIf(x.there == t && n.a == nil)
			}
		}
	}
	use := func(n *entry) int { // the turn that makes or finishes n, or first wants it
		if n.a != nil {
			return n.made
		} else if n.beside {
			return n.there - 1
		}
		t := len(turns)
		for _, p := range m.nodes {
			if p.a == n || p.b == n {
				t = min(t, p.made-1)
			}
		}
		return t
	}
	last, full := map[*entry]int{}, make([]int, len(turns)+2)
	for _, p := range m.nodes {
		for _, x := range p.needs() {
			last[x] = max(last[x], use(p)+oneIf(p.inLine())+1)
		}
	}
	for _, n := range m.nodes { // the old state has to be read first, and the places have to suffice
		cost += 1000 * oneIf(n.after != nil && last[n.after] > use(n))
		for t := max(use(n), 0); n.at == never && t < last[n]; t++ {
			full[t] += 2 - oneIf(n.small())
		}
	}
	return cost + 1000*max(slices.Max(full)-26, 0)
}
