package main

import (
	"slices"
	"strings"
)

// Formulas (formula.go) on elements of hybrid521.go. A sum behind = is carried beside a later product, or between two
// products if the line begins with "between:"; straight needs no such word. One behind ~ may add up products. A left
// factor and the factor of a square are carried. An entry is a product, a sum or an input.
type entry struct {
	name        string
	a, b        *entry // of a product
	times       []int  // of a sum
	terms       []*entry
	carried     bool
	beside      bool   // carried beside a product
	rides       bool   // a product that is added up before its sum is due
	after       *entry // whose place it takes
	left, stays bool   // a product that the step before has left, or that is left for the next (FH)
	uses        string // as a factor
	limbs       [9]extent
	factor      *inMemory
	given       func(*hybrid) *fiveVectors  // loads an input
	keep        func(*hybrid, *fiveVectors) // stores a result
	at          int                         // its place, or never
	made, there int                         // the turn of a product, and the first that can read the value
}

type sheet struct {
	name   string // in gen/orders.txt
	pool   *[][2]uint64
	named  map[string]*entry
	nodes  []*entry
	places []int     // in the frame; the first is spare
	until  []int     // the last turn that reads each half of a place
	reload []string  // what the text between calls needs again, since a leaf takes these registers
	shift  int       // in v26
	rows   *turnRows // the text between calls as data, for runTurns
}

func (m *sheet) add(n *entry) *entry {
	n.at, m.nodes = never, append(m.nodes, n)
	return n
}

// collect adds the terms to the sum. A right factor that is more than a name becomes a sum that is not carried.
func (m *sheet) collect(sum *entry, terms []monomial) {
	named := func(t monomial) *entry {
		require(t.a == nil && t.call == "", "not a name")
		require(m.named[t.name] != nil, "no value "+t.name)
		return m.named[t.name]
	}
	for _, t := range terms {
		if sum.times = append(sum.times, t.c); t.a == nil {
			sum.terms = append(sum.terms, named(t))
			continue
		}
		require(len(t.a) == 1 && t.a[0].c == 1, "a left factor is a name")
		x, y := named(t.a[0]), &entry{name: "a sum"}
		if len(t.b) == 1 && t.b[0].c == 1 {
			y = named(t.b[0])
		} else {
			m.collect(y, t.b)
			m.add(y)
		}
		require(x.carried, x.name+" is not carried")
		if x == y {
			x.uses += "s"
		} else {
			x.uses, y.uses = x.uses+"l", y.uses+"r"
		}
		sum.terms = append(sum.terms, m.add(&entry{name: x.name + "·" + y.name, a: x, b: y}))
	}
}

func (m *sheet) read(text string) {
	for _, line := range formulas(text) {
		line.knows("between")
		require(len(line.names) == 1 && (line.sign == "=" || !line.has("between")), "cannot write "+line.text)
		x := &entry{name: line.names[0], carried: line.sign != "~", beside: line.sign == "=" && !line.has("between")}
		if m.collect(x, line.terms(0)); line.sign == ":=" {
			require(slices.Equal(x.times, []int{1}) && x.terms[0].a != nil, "not a product: "+line.text)
			m.named[x.name] = x.terms[0]
		} else {
			m.named[x.name] = m.add(x)
		}
		for k, y := range x.terms {
			later := slices.ContainsFunc(x.terms[:k], func(z *entry) bool { return z.a != nil })
			y.rides = y.rides || y.a != nil && (later || x.times[k] > 2 || x.times[k] < 1)
		}
	}
}

func (n *entry) needs() []*entry {
	return append(slices.Clone(n.terms), n.a, n.b)[:len(n.terms)+2*oneIf(n.a != nil)]
}

// A turn is a call of a leaf: a product, and a carried sum beside it, which takes up one earlier product. That is one of
// its terms, or rides along to be added up. Either may be missing.
type turn struct{ product, sum, open *entry }

// ready says whether all that n rests on is there before turn t, but for the product except.
func (n *entry) ready(t int, except *entry) bool {
	return !slices.ContainsFunc(n.needs(), func(x *entry) bool {
		if x.inLine() {
			return !x.ready(t, nil)
		}
		return x.given == nil && x.there > t && (x != except || x.made >= t)
	})
}

func (n *entry) called() string {
	if n == nil {
		return "−"
	}
	return n.name
}

// inLine says that n is made between the calls.
func (n *entry) inLine() bool { return n.a == nil && n.given == nil && !n.beside }

// small are squares and sums in brackets, which take half a place.
func (n *entry) small() bool { return n.a != nil && n.a == n.b || n.a == nil && !n.carried }

// order fills the turns. What comes first in gen/orders.txt, or else in the text, is taken as soon as it is ready.
func (m *sheet) order() (turns []turn) {
	called := slices.DeleteFunc(slices.Clone(m.nodes), (*entry).inLine)
	if order := findTurns(m, called); order != nil { // under PLAIN too, since the frame has room for this order alone
		require(slices.Equal(slices.Sorted(slices.Values(order)), steps(0, 1, len(called))), "the order of "+m.name+" is for another formula")
		for i, n := range slices.Clone(called) {
			called[slices.Index(order, i)] = n
		}
	}
	return m.fill(called)
}

// findTurns is replaced by a search in TestFindTurns.
var findTurns = func(m *sheet, _ []*entry) []int {
	require(orders[m.name] != nil || m.name == "" || m.name == "first521", "no order for "+m.name) // these two run once
	return orders[m.name]
}

func (m *sheet) fill(called []*entry) (turns []turn) {
	for _, n := range m.nodes {
		n.made, n.there = never, never
		if n.left {
			n.made = -1
		}
	}
	first := func(ok func(n *entry) bool) *entry {
		if k := slices.IndexFunc(called, ok); k >= 0 {
			return called[k]
		}
		return nil
	}
	for t := 0; first(func(n *entry) bool { return n.there == never && (!n.stays || n.made == never) }) != nil; t++ {
		closed := func(n *entry) *entry { // the first product among the terms of n that is not added up
			for k, x := range n.terms {
				if x.a != nil && x.there == never && n.times[k] > 0 && n.times[k] < 3 {
					return x
				}
			}
			return nil
		}
		var now turn
		if now.sum = first(func(n *entry) bool { return n.beside && n.there == never && n.ready(t, closed(n)) }); now.sum != nil {
			now.open, now.sum.there = closed(now.sum), t+1
		}
		if now.open == nil {
			now.open = first(func(n *entry) bool { return n.rides && n.made < t && n.there == never })
		}
		if now.open != nil {
			now.open.there = t + 1
		}
		if now.product = first(func(n *entry) bool { return n.a != nil && n.made == never && n.ready(t, nil) }); now.product != nil {
			now.product.made = t
		}
		require(now != turn{}, "the formula is stuck")
		turns = append(turns, now)
	}
	return turns
}

// Places in the frame hold an element as five vectors and a factor, or a product. One is free from its last reader on.
// What is small tries the upper half first.
const placeBytes = 320

func (m *sheet) place(n *entry, t int, last map[*entry]int) int {
	half := n.small()
	for next := 0; n.at == never; next++ {
		require(next < len(m.until), "the frame is full")
		if k := next ^ oneIf(half); m.until[k] < t && (half || k%2 == 0 && m.until[k+1] < t) {
			n.at, m.until[k], m.until[k+oneIf(!half)] = m.places[k/2]+k%2*placeBytes/2, last[n], last[n]
		}
	}
	return n.at
}

const dropped = 64 // a shift that leaves nothing of the earlier product in the sum

// write puts down the calls, and before each the sums that it takes. A sum in brackets is written one turn ahead. The
// ranges of a call come from the functions that write the leaf, run on the ranges at hand; TestComb521Text follows the
// text. A leaf with no earlier product adds up whatever the spare place holds and shifts it out; one with no sum carries
// whatever v0 to v4 hold into the spare place.
func (m *sheet) write(f *file) {
	turns, last, read, firstUse := m.order(), map[*entry]int{}, map[*entry]bool{}, map[*entry]int{}
	free := func(n *entry, t int) {
		require(n.after == nil || !read[n.after] || last[n.after] < t, "the state is overwritten too soon")
	}
	var reads func(n *entry, t int)
	reads = func(n *entry, t int) {
		for _, x := range n.needs() {
			if last[x], read[x] = max(last[x], t), true; x.inLine() && firstUse[x] == 0 {
				firstUse[x] = t + 1
				reads(x, t)
			}
		}
	}
	for t, now := range turns {
		for _, n := range []*entry{now.product, now.sum} {
			if n != nil {
				reads(n, t)
			}
		}
	}
	for _, n := range m.nodes {
		if n.keep != nil {
			reads(n, n.terms[0].there)
		}
	}
	put := func(h *hybrid) {
		if m.rows != nil {
			return
		}
		for _, load := range m.reload {
			if r := strings.Trim(strings.Fields(load)[1], ","); slices.ContainsFunc(h.list, func(s *instr) bool { return strings.Contains(s.text, r) }) {
				f.op("%s", load)
			}
		}
		if len(h.list) > 0 {
			h.plan.write(f)
		}
	}
	for t, now := range append(turns, turn{}) {
		h := newHybrid(m.pool)
		value := func(n *entry, except *entry) (times []int, terms []*fiveVectors) {
			for k, x := range n.terms {
				if x == except {
					continue
				} else if times = append(times, n.times[k]); x.given != nil {
					terms = append(terms, x.given(h))
				} else {
					terms = append(terms, stored521(x.at, x.limbs)(h))
				}
			}
			return times, terms
		}
		for _, n := range m.nodes {
			if n.inLine() && n.factor == nil && n.ready(t, nil) && firstUse[n]-2 <= t {
				h.heading(n.name)
				times, terms := value(n, nil)
				x := h.sum(times, terms, nothingLater)
				m.rows.sum(n, nil, h.times, terms, nothingLater, x)
				if n.carried {
					x = h.carry(x)
				}
				if n.limbs, n.factor = x.r, (&inMemory{}); n.keep != nil {
					n.keep(h, x)
					m.rows.entry(n)
					continue
				}
				free(n, t)
				n.factor = laidOut(m.place(n, t, last), n.uses, 80, x.r)
				if n.carried {
					m.rows.call("ns", dropped, n.at, 0, 0, 0, m.places[0], n.name)
				} else {
					m.rows.factor(n)
				}
				if h.write(x, n.factor); n.carried {
					h.move("st", n.at, x.v[:], fiveAt)
				}
			}
		}
		if t == len(turns) {
			put(h)
			break
		}
		kinds, shift, out := []byte("ns"), dropped, m.places[0]
		dry := newHybrid(nil) // for the ranges
		dry.bases = map[int]string{0: "x0"}
		if p := now.product; p != nil {
			if kinds[0] = "ms"[oneIf(p.a == p.b)]; p.a == p.b {
				dry.square(p.a.factor.moved(), 0)
				p.limbs = dry.columns(p.a.factor, 0).r
			} else {
				dry.product(p.a.factor.moved(), p.b.factor.moved(), 0)
				p.limbs = dry.blocks(p.a.factor, p.b.factor, 0).r
			}
		}
		if s := now.sum; s != nil {
			h.heading(s.name)
			later := nothingLater
			if k := slices.Index(s.terms, now.open); k >= 0 {
				require(s.times[k] == 1 || s.times[k] == 2, "a leaf takes a product once or twice")
				require(!slices.Contains(s.terms[k+1:], now.open), "a product is named twice in a sum")
				shift = s.times[k] - 1
				for i := range later {
					later[i] = now.open.limbs[i].up(shift)
				}
			}
			times, terms := value(s, now.open)
			x := h.sum(times, terms, later)
			m.rows.sum(s, now.open, h.times, terms, later, x)
			for r, v := range x.v {
				h.into(r, v)
			}
			s.limbs = dry.carry(x).r
			out = m.place(s, t, last)
			free(s, t)
			s.factor = laidOut(out, "slr", 80, s.limbs)
		}
		if m.rows != nil {
			a, b, to, from := 0, 0, 0, m.places[0]
			if p := now.product; p != nil {
				a, b, to = p.a.at, p.b.at, m.place(p, t, last)
				free(p, t)
			}
			if now.open != nil {
				kinds[1], from = "ms"[oneIf(now.open.a == now.open.b)], now.open.at
			}
			m.rows.call(string(kinds), shift, out, a, b, to, from, now.product.called()+"; "+now.open.called()+"; "+now.sum.called())
			continue
		}
		put(h)
		if shift != m.shift {
			f.op("movi v26.16b, #%d", shift)
		}
		m.shift = shift
		if p := now.product; p != nil {
			point(f, "x0", p.a.at)
			if p.a != p.b {
				point(f, "x2", p.b.at)
			}
			point(f, "x4", m.place(p, t, last))
			free(p, t)
		}
		if point(f, "x6", out); now.open != nil {
			kinds[1] = "ms"[oneIf(now.open.a == now.open.b)]
			point(f, "x5", now.open.at)
		} else {
			point(f, "x5", m.places[0])
		}
		f.op("bl Lleaf521_%s // %s; %s; %s", kinds, now.product.called(), now.open.called(), now.sum.called())
	}
}

// straight writes all products out, in the order of the text, into one plan, which weaves the sums in among them. A
// product is added up where it is first read. Factors have the words for their uses alone, and take room from the
// frame between from and to, which is free again one product after the last reader. A new value of the state takes the
// place of the old one, which no later line can name.
func (m *sheet) straight(h *hybrid, from, to int) {
	at, last, products := map[*entry]int{}, map[*entry]int{}, 0
	for _, n := range m.nodes {
		products += oneIf(n.a != nil && !n.left)
		at[n] = products
		for _, x := range n.needs() {
			if _, read := last[x]; !n.left && (n.a != nil || x.a != nil && !read) {
				last[x] = products
			}
		}
	}
	until := slices.Repeat([]int{-1}, (to-from)/16)
	room := func(n *entry, bytes int) int {
		for k := 0; n.at == never; k++ {
			require(k+bytes/16 <= len(until), "the frame is full")
			if free := until[k : k+bytes/16]; slices.Max(free) < at[n] {
				n.at = from + 16*k
				copy(free, slices.Repeat([]int{last[n]}, len(free)))
			}
		}
		return n.at
	}
	values := map[*entry]*fiveVectors{}
	value := func(x *entry) *fiveVectors {
		if values[x] == nil && x.given != nil {
			values[x] = x.given(h)
		} else if values[x] == nil && x.a == x.b {
			values[x] = h.columns(x.a.factor, x.at)
		} else if values[x] == nil {
			values[x] = h.blocks(x.a.factor, x.b.factor, x.at)
		}
		return values[x]
	}
	for _, n := range m.nodes {
		if h.heading(n.name); n.left {
			continue
		} else if n.a != nil && n.a == n.b {
			h.square(n.a.factor, room(n, n.bytes()))
			continue
		} else if n.a != nil {
			h.product(n.a.factor, n.b.factor, room(n, n.bytes()))
			continue
		}
		h.have = map[[2]uint64]*planned{}
		var terms []*fiveVectors
		for _, x := range n.terms {
			terms = append(terms, value(x))
		}
		x := terms[0]
		if n.keep == nil || n.carried || !slices.Equal(n.times, []int{1}) {
			x = h.sum(n.times, terms, nothingLater)
		}
		if n.carried {
			x = h.carry(x)
		}
		if values[n], n.limbs = x, x.r; n.keep != nil {
			n.keep(h, x)
		}
		if n.uses != "" {
			n.factor = dense(0, n.uses, x.r)
			n.factor.at = room(n, 8*len(n.factor.offset))
			h.write(x, n.factor)
		}
	}
}

// bytes is the size of a product before it is added up.
func (n *entry) bytes() int { return 288 - 128*oneIf(n.a == n.b) }

var nothingLater = [9]extent(slices.Repeat([]extent{between(0, 0)}, 9))

// dense is laidOut without gaps.
func dense(at int, uses string, limbs [9]extent) *inMemory {
	m, next := laidOut(at, uses, 0, limbs), 0
	for n, words := range factorWords {
		if serves(n, uses) {
			m.offset[words[0]], m.offset[words[1]], next = next, next+8, next+16
		}
	}
	return m
}

// moved is the factor at place 0.
func (m inMemory) moved() *inMemory { m.at = 0; return &m }
