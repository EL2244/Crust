package main

import (
	"fmt"
	"os"
	"slices"
	"strings"
)

// dump writes a plan that has an order for tools/order64/search.c, if DUMP names a directory, and prints its number.
func (p *plan) dump(f *file, list []*instr) bool {
	dir := os.Getenv("DUMP")
	if dir == "" || !slices.Contains(searched, p.order) {
		return false
	}
	fmt.Println(plans, p.order)
	var s, t strings.Builder
	id, home, cells := map[*instr]int{}, map[*planned]int{}, map[*cell]int{}
	var homes []*planned
	for i, x := range p.list {
		id[x] = i
		for _, h := range x.homes() {
			if _, ok := home[h]; !ok {
				home[h], homes = len(homes), append(homes, h)
			}
		}
		if c := x.cell(); c != nil {
			if _, ok := cells[c]; !ok {
				cells[c] = len(cells)
			}
		}
	}
	from, to := p.ends()
	fmt.Fprintln(&t, len(p.list), len(homes), len(cells), from+p.scratch, to)
	for _, h := range homes {
		fmt.Fprintln(&t, oneIf(h.vector), oneIf(h.address))
	}
	fmt.Fprintf(&s, "\t.arch armv8.2-a+sve2\n\t.data\n\t.globl words%d\nwords%[1]d:\n", plans)
	for _, x := range p.list {
		n := strings.Count(x.text, "@")
		variant := func(k, at int) {
			var r []any
			for j := range n {
				r = append(r, oneIf(j == k))
			}
			text := fmt.Sprintf(strings.ReplaceAll(x.text, "@", "%d"), r...)
			text = f.print(f, strings.Replace(text, "$", fmt.Sprint(at), 1))
			require(!strings.Contains(text, "\n"), text)
			fmt.Fprintln(&s, "\t"+text)
		}
		for k := -1; k < n; k++ {
			variant(k, 0)
		}
		variant(-1, 16)
		c, loads := -1, 0
		if x.cell() != nil {
			c, loads = cells[x.cell()], x.cell().loads
		}
		fmt.Fprint(&t, n, " ", oneIf(x.inPlace), " ", c, " ", loads, " ", oneIf(x.pipe == pipeStore), " ", len(x.out), " ", len(x.in), " ", len(x.after))
		for _, v := range x.out {
			fmt.Fprint(&t, " ", home[v.home])
		}
		for _, v := range x.in {
			fmt.Fprint(&t, " ", home[v.home])
		}
		for u := range x.after {
			fmt.Fprint(&t, " ", id[u])
		}
		fmt.Fprintln(&t)
	}
	for _, x := range list {
		fmt.Fprint(&t, id[x], " ")
	}
	os.WriteFile(fmt.Sprintf("%s/plan%d.txt", dir, plans), []byte(t.String()), 0o644)
	os.WriteFile(fmt.Sprintf("%s/plan%d.s", dir, plans), []byte(s.String()), 0o644)
	return true
}
