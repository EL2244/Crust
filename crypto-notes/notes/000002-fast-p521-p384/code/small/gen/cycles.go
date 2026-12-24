package main

import (
	"slices"
	"strings"
)

// byCycles puts the values of a graph into an order to begin with. It goes backwards, cycle by cycle, and takes three whose
// readers have their places and that have the longest way behind them, while registers last. It bears on speed alone.
func (g *graph) byCycles(room int) {
	before, depth, readers, ready, live := g.needs(), map[*value]int{}, map[*value]int{}, map[*value]int{}, map[*value]bool{}
	delay := func(v *value) int {
		switch {
		case strings.HasPrefix(v.op, "VPMADD"):
			return 4
		case strings.HasPrefix(v.op, "VPERM") || v.op == "VALIGNQ":
			return 3
		case v.op == "store":
			return 9
		case v.op[0] != 'V' || v.op == "VPXORQ":
			return 0
		}
		return 1
	}
	port := func(v *value) int { // products and shifts have two, moves across lanes the third
		return oneIf(delay(v) == 4 || strings.HasPrefix(v.op, "VPS") && v.op != "VPSUBQ" && v.op != "VPSHUFB") + 2*oneIf(delay(v) == 3)
	}
	for _, v := range g.values {
		for _, x := range before[v] {
			depth[v], readers[x] = max(depth[v], depth[x]+delay(x)), readers[x]+1
		}
	}
	left := slices.SortedStableFunc(slices.Values(g.values), func(a, b *value) int { return depth[b] - depth[a] })
	uses := map[*value]int{}
	for _, v := range g.values {
		for _, x := range v.in {
			uses[x]++
		}
	}
	g.values = nil
	for now, idle := 0, 0; len(left) > 0; now++ {
		free := [3]int{3, 2, 1}
		for _, v := range left {
			more := -oneIf(live[v])
			for _, x := range slices.Compact(slices.Clone(v.in)) {
				more += oneIf(!live[x] && (!x.loaded() || uses[x] > 1))
			}
			if readers[v] == 0 && (delay(v) == 0 || ready[v] <= now && free[0] > 0 && free[port(v)] > 0 && (more <= 0 || len(live)+more <= room+idle)) {
				free[0], free[port(v)] = free[0]-oneIf(v.op[0] == 'V' && delay(v) > 0), free[port(v)]-oneIf(port(v) > 0)
				g.values, readers[v] = append(g.values, v), nothing
				delete(live, v)
				for _, x := range v.in {
					if uses[x]--; !x.loaded() || uses[x] > 0 {
						live[x] = true
					} else {
						delete(live, x)
					}
				}
				for _, x := range before[v] {
					readers[x], ready[x] = readers[x]-1, max(ready[x], now+delay(x))
				}
			}
		}
		n := len(left)
		if left = slices.DeleteFunc(left, func(v *value) bool { return readers[v] == nothing }); len(left) < n {
			idle = 0
		} else {
			idle++
		}
	}
	slices.Reverse(g.values)
}
