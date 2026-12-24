package main

import (
	"fmt"
	"maps"
	"os"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The chains of c/windows.c and rust/src/windows.rs are written from gen/chains, where formulas stand as in the note's
// catalogue. A program becomes a list of instructions on the elements of a room. The state comes first, then what the
// program is given, then what it needs in between.
var given = []string{"x", "n", "x2", "n2", "ff"}

const givenAt, resultsAt, spareAt, zeroAt, oneAt = 6, 12, 16, 254, 255

// A node is an element, or the instruction that makes it.
type node struct {
	code          string // empty for what is there at the start
	a, b          *node
	weight, round int
	at, last      int // its element, and the place of its last reader
	made          int // after so many others
}

type formula struct {
	terms     map[string]*node // by instruction and operands, so that nothing is computed twice
	zero, one *node
	round     int // that of the products before the formula in hand, whose own rounds count on from it
}

func (p *formula) make(code string, a, b *node) *node {
	key := fmt.Sprintf("%s %p %p", code, a, b)
	if p.terms[key] == nil {
		t := &node{code: code, a: a, b: b, weight: 1, round: max(a.round, b.round), at: nothing, made: len(p.terms)}
		if code == "ADD" {
			t.weight = a.weight + b.weight
		} else if code != "SUB" {
			t.round++
		}
		p.terms[key] = t
	}
	return p.terms[key]
}

func (p *formula) carried(a *node) *node { return p.make("SUB", a, p.zero) }

// sum carries the heavier operand where the weight would pass the limit of c/machine.h.
func (p *formula) sum(a, b *node) *node {
	for a.weight+b.weight > layout("MAX_WEIGHT") {
		if a == b {
			a = p.carried(a)
			b = a
		} else if a.weight > b.weight {
			a = p.carried(a)
		} else {
			b = p.carried(b)
		}
	}
	return p.make("ADD", a, b)
}

func (p *formula) multiple(k int, a *node) *node {
	switch {
	case k == 0:
		return p.zero
	case k == 1:
		return a
	case k%3 == 0 && a.weight <= 2:
		return p.multiple(k/3, p.sum(p.sum(a, a), a))
	case k%2 == 1:
		return p.sum(p.multiple(k-1, a), a)
	}
	return p.multiple(k/2, p.sum(a, a))
}

var symbol = regexp.MustCompile("[A-Za-z_][A-Za-z0-9']*|[0-9]+|\\^2|\\S")

// expression reads a sum of products with whole coefficients, up to a closing bracket.
func (p *formula) expression(words *[]string, names map[string]*node) *node {
	var sides [2]*node
	for side := 0; len(*words) > 0 && (*words)[0] != ")"; {
		if w := (*words)[0]; w == "+" || w == "-" {
			side, *words = oneIf(w == "-"), (*words)[1:]
		}
		require(len(*words) > 0 && !strings.Contains("+-)", (*words)[0]), "a term is missing")
		k, product := 1, (*node)(nil)
		for len(*words) > 0 && !strings.Contains("+-)", (*words)[0]) {
			w := (*words)[0]
			*words = (*words)[1:]
			if number, err := strconv.Atoi(w); err == nil {
				k *= number
				continue
			}
			factor := names[w]
			if w == "(" {
				factor = p.expression(words, names)
				require(len(*words) > 0, "a bracket is open")
				*words = (*words)[1:]
			}
			require(factor != nil, "unknown: "+w)
			if len(*words) > 0 && (*words)[0] == "^2" {
				factor, *words = p.make("SQR", factor, factor), (*words)[1:]
			}
			if product != nil {
				factor = p.make("MUL", product, factor)
			}
			product = factor
		}
		if product == nil {
			product = p.one
		}
		if x := p.multiple(k, product); sides[side] == nil {
			sides[side] = x
		} else {
			sides[side] = p.sum(sides[side], x)
		}
	}
	if sides[0] == nil {
		sides[0] = p.zero
	}
	if sides[1] == nil {
		return sides[0]
	}
	return p.make("SUB", sides[0], sides[1])
}

// run follows lines of the form name = expression, results = macro(arguments) or results = formula arguments. A mark # r
// holds the product of its line back to round r.
func (p *formula) run(lines []string, names map[string]*node, macros map[string][]string) {
	for _, line := range lines {
		line, mark, _ := strings.Cut(line, "#")
		left, right, _ := strings.Cut(line, "=")
		results, words := strings.Fields(strings.ReplaceAll(left, ",", " ")), symbol.FindAllString(right, -1)
		body, head := macros[words[0]], strings.Fields(right)
		if text, err := os.ReadFile("gen/chains/" + head[0] + ".formula"); err == nil {
			macros = map[string][]string{}
			for _, m := range regexp.MustCompile("(?s)(macro|program) (.*?)\nend").FindAllStringSubmatch(string(text), -1) {
				if body = strings.Split(m[2], "\n"); m[1] == "macro" {
					macros[symbol.FindString(m[2])] = body
				}
			}
			words, p.round = head, slices.Max(append([]int{0}, roundsOf(names, head[1:])...))
		}
		if body == nil {
			before := len(p.terms)
			x := p.expression(&words, names)
			require(len(words) == 0 && len(results) == 1, "not one expression: "+line)
			if r, err := strconv.Atoi(strings.TrimSpace(mark)); err == nil && x.made >= before { // not if it may have readers
				x.round = max(x.round, p.round+r)
			}
			names[results[0]] = x
			continue
		}
		in, out, _ := strings.Cut(strings.NewReplacer(",", " ", "(", " ", ")", " ").Replace(body[0]), "->")
		arguments, inner := slices.DeleteFunc(words[1:], func(w string) bool { return strings.Contains("(),", w) }), map[string]*node{}
		for i, name := range strings.Fields(in)[len(strings.Fields(in))-len(arguments):] {
			inner[name] = names[arguments[i]]
		}
		p.run(body[1:], inner, macros)
		require(len(strings.Fields(out)) == len(results), "the results of "+words[0])
		for i, name := range strings.Fields(out) {
			names[results[i]] = inner[name]
		}
	}
}

func roundsOf(names map[string]*node, list []string) (r []int) {
	for _, name := range list {
		r = append(r, names[name].round)
	}
	return r
}

// compile returns the instructions, the size of the room and the weights of the results. The state has the weights in
// heavy. Results go to the elements from at on, and are carried if their weight is above most.
func compile(lines, state, results []string, heavy []int, at, most, lanes int) (list [][5]any, room int, weights []int) {
	p := &formula{terms: map[string]*node{}, zero: &node{weight: 1, at: zeroAt, made: nothing}, one: &node{weight: 1, at: oneAt, made: nothing}}
	names, holds := map[string]*node{}, map[int]*node{}
	for i, name := range slices.Concat(state, make([]string, givenAt-len(state)), given) {
		names[name] = &node{weight: 1, at: i, made: nothing}
		if holds[i] = names[name]; i < len(state) {
			names[name].weight = heavy[i]
		}
	}
	p.run(lines, names, nil)
	var wanted []*node
	for _, name := range results {
		if names[name].weight > most {
			names[name] = p.carried(names[name])
		}
		wanted, weights = append(wanted, names[name]), append(weights, names[name].weight)
	}
	// The order: round by round, the sums that the products need and then the products, in groups.
	var order [][]*node
	seen, products := map[*node]bool{}, map[int][]*node{}
	var find, place func(t *node)
	find = func(t *node) {
		if !seen[t] && t.code != "" {
			seen[t] = true
			find(t.a)
			find(t.b)
			if t.code == "MUL" || t.code == "SQR" {
				products[t.round] = append(products[t.round], t)
			}
		}
	}
	place = func(t *node) {
		if seen[t] {
			seen[t] = false
			place(t.a)
			place(t.b)
			order = append(order, []*node{t})
		}
	}
	for _, t := range wanted {
		find(t)
	}
	for _, r := range slices.Sorted(maps.Keys(products)) {
		slices.SortStableFunc(products[r], func(a, b *node) int { return strings.Compare(a.code, b.code) })
		for _, t := range products[r] {
			place(t.a)
			place(t.b)
			seen[t] = false
		}
		order = slices.AppendSeq(order, slices.Chunk(products[r], lanes))
	}
	for _, t := range wanted {
		place(t)
	}
	for i, group := range order {
		for _, t := range group {
			t.a.last, t.b.last = i, i
		}
	}
	for _, t := range wanted {
		t.last = never
	}
	// Elements: a run is free when all that it holds has been read for the last time.
	run := func(n, now int) int {
		for from := spareAt; ; from += n + n%2*(n-1)/2 {
			free := true
			for e := from; e < from+n; e++ {
				free = free && (holds[e] == nil || holds[e].last < now)
			}
			if free {
				room = max(room, from+n)
				return from
			}
		}
	}
	factors := map[int][2]int{}
	for i, group := range order {
		t, n := group[0], len(group)
		for j := i; j < len(order); j++ { // the next group of products takes its factors as they are made
			if g := order[j]; len(g) > 1 {
				if _, done := factors[j]; !done {
					var runs [2]int
					for side := range 2 - oneIf(g[0].code == "SQR") {
						runs[side] = run(len(g), i)
						for l, u := range g {
							f := []*node{u.a, u.b}[side]
							if holds[runs[side]+l] = (&node{last: j}); f.at == nothing && f.code != "MUL" && f.code != "SQR" {
								f.at, holds[runs[side]+l] = runs[side]+l, f
							}
						}
					}
					factors[j] = runs
				}
				break
			} else if g[0].code == "MUL" || g[0].code == "SQR" {
				break
			}
		}
		if n > 1 {
			runs := factors[i]
			for side := range 2 - oneIf(t.code == "SQR") {
				for l, u := range group {
					if f := []*node{u.a, u.b}[side]; f.at != runs[side]+l {
						list = append(list, [5]any{"FILL", 1, runs[side] + l, f.at, 0})
					}
				}
			}
			to := run(n, i)
			for l, u := range group {
				u.at, holds[to+l] = to+l, u
			}
			list = append(list, [5]any{t.code, n, to, runs[0], runs[1-oneIf(t.code == "SQR")]})
			continue
		}
		if k := slices.Index(wanted, t); t.at == nothing && k >= 0 && (holds[at+k] == nil || holds[at+k].last <= i) {
			t.at = at + k
		} else if t.at == nothing {
			t.at = run(1, i+1)
		}
		holds[t.at] = t
		list = append(list, [5]any{t.code, 1, t.at, t.a.at, t.b.at})
	}
	for k, t := range wanted {
		if t.at != at+k {
			require(holds[at+k] == nil || holds[at+k].last != never || t.at == at+k, "results trade places")
			list = append(list, [5]any{"FILL", 1, at + k, t.at, 0})
		}
	}
	return list, room, weights
}

// chains returns the text of c/chains.h and rust/src/chains.rs.
func chains() (c, rust string) {
	var all [][5]any
	var rows []string
	text := regexp.MustCompile("(?m)^#.*\n").ReplaceAllString(string(source("gen/chains/chains.txt")), "")
	for _, chain := range strings.Split(text, "chain ")[1:] {
		parts := regexp.MustCompile("\n(state|enter|twice|seam|leave)").Split(chain, -1)
		head, state := strings.Fields(parts[0]), strings.Fields(parts[1])
		lanes, _ := strconv.Atoi(head[4])
		selected := slices.Contains(head, "selected")
		require(!selected || head[1] == "4", "choose in c/windows.c reads the first of four tables")
		programs := [4][]string{}
		for i, part := range parts[2:] {
			programs[i] = slices.DeleteFunc(regexp.MustCompile("[;\n]").Split(part, -1), func(s string) bool { return strings.TrimSpace(s) == "" })
		}
		heavy := slices.Repeat([]int{1}, len(state))
		for stable := false; !stable; { // the state is as heavy as any program leaves it
			stable = true
			for _, lines := range programs[:3] {
				_, _, weights := compile(lines, state, state, heavy, 0, 4, lanes)
				for i, w := range weights {
					stable, heavy[i] = stable && w <= heavy[i], max(w, heavy[i])
				}
			}
		}
		starts, room := []int{len(all)}, spareAt
		for i, lines := range programs {
			results, at, most := state, 0, 4
			if i == 3 {
				results, at, most = [][]string{{"X", "N", "ZZ", "ZZZ"}, {"X", "ZZ", "X2", "ZZ2"}}[oneIf(selected)], resultsAt, 1
			}
			list, size, _ := compile(lines, state, results, heavy, at, most, lanes)
			all, room = append(all, list...), max(room, size)
			starts = append(starts, len(all))
		}
		require(room < zeroAt, "the room")
		rows = append(rows, fmt.Sprintf("%s, %s, %s, %s, %s, %s, %d, %d, %d, %s|%s", head[1], head[2], head[6], head[7], head[9], head[10],
			oneIf(slices.Contains(head, "parts")), oneIf(selected), room, strings.ReplaceAll(listed(starts), " ", ", "), head[0]))
	}
	c = "/* Code generated by go run ./gen from gen/chains. DO NOT EDIT. */\nstatic const chain chains[] = {\n"
	rust = "// Code generated by go run ./gen from gen/chains. DO NOT EDIT.\nuse crate::machine::*;\n\n#[rustfmt::skip]\n" +
		fmt.Sprintf("pub const CHAINS: [[i32; 14]; %d] = [\n", len(rows))
	for _, row := range rows {
		numbers, name, _ := strings.Cut(row, "|")
		c += "    {{" + numbers + "}}, /* " + name + " */\n"
		rust += "    [" + numbers + "], // " + name + "\n"
	}
	c += "};\nstatic const uint8_t steps[][5] = {"
	rust += fmt.Sprintf("];\n#[rustfmt::skip]\npub static STEPS: [(Code, [u8; 4]); %d] = [", len(all))
	for i, x := range all {
		if i%5 == 0 {
			c, rust = c+"\n   ", rust+"\n   "
		}
		c += fmt.Sprintf(" {%v, %v, %v, %v, %v},", x[:]...)
		rust += fmt.Sprintf(" (%v, [%v, %v, %v, %v]),", x[:]...)
	}
	return c + "\n};\n", rust + "\n];\n"
}
