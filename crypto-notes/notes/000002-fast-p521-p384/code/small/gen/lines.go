package main

import (
	"slices"
	"strings"
)

// Routines on words take their lines (formula.go) from here. Factors are names, and half is the only call. The writer of
// a field turns lines into code, and tests work them out on numbers.

// A residue is a value of a line or an input. It lies so many bytes into the frame, or into the row if inRow.
type residue struct {
	name     string
	at       int
	inRow    bool
	pinned   bool // to its place
	wide     bool // by :=
	loose    bool // by ~
	class    int  // of ranges, which the field defines
	by, last *equation
}

// An addend is c·a·b, or c·a without b.
type addend struct {
	c    int
	a, b *residue
}

type equation struct {
	text  string
	to    *residue
	sum   []addend
	half  bool
	after []*equation // which read what stood at the place of to
}

type lines struct {
	list   []*equation
	source []formulaLine // as written, for tests
	now    map[string]*residue
	fixed  map[string]int
}

func newLines() *lines { return &lines{now: map[string]*residue{}, fixed: map[string]int{}} }

// pin gives names their places, size bytes apart. All their values lie there.
func (p *lines) pin(names string, at, size int) {
	for i, name := range strings.Fields(names) {
		p.fixed[name] = at + size*i
	}
}

// given says that pinned names have values, and row that names are found in the row.
func (p *lines) given(names string, class int) {
	for _, name := range strings.Fields(names) {
		at, ok := p.fixed[name]
		require(ok, name+" has no place")
		p.now[name] = &residue{name: name, at: at, pinned: true, class: class}
	}
}
func (p *lines) row(name string, at, class int) {
	p.now[name] = &residue{name: name, at: at, inRow: true, pinned: true, class: class}
}

// same gives values second names, in pairs of the new and the old one.
func (p *lines) same(pairs ...string) {
	for i := 0; i < len(pairs); i += 2 {
		p.now[pairs[i]] = p.now[pairs[i+1]]
	}
}

// run adds lines, with names replaced by pairs.
func (p *lines) run(text string, pairs ...string) {
	for _, f := range formulas(withNames(text, pairs...)) {
		f.knows()
		require(len(f.names) == 1, "no lanes here: "+f.text)
		read := func(s monomial) *residue {
			x := p.now[s.name]
			require(s.a == nil && s.c == 1, "a factor is a name: "+f.text)
			require(x != nil, "read before it is written: "+s.name)
			return x
		}
		l, name, sum := &equation{text: f.text}, f.names[0], f.terms(0)
		for _, s := range sum {
			l.half = s.call == "half"
			require(s.call == "" || l.half && len(sum) == 1, "half stands alone, and is the only call: "+f.text)
			if s.a == nil {
				l.sum = append(l.sum, addend{s.c, read(monomial{c: 1, name: s.name}), nil})
				continue
			}
			require(len(s.a)+len(s.b) == 2 && s.a[0].call+s.b[0].call == "", "a factor is a name: "+f.text)
			l.sum = append(l.sum, addend{s.c, read(s.a[0]), read(s.b[0])})
		}
		require(f.sign != ":=" || len(sum) == 1 && sum[0].c == 1 && sum[0].a != nil, "only plain products wait: "+f.text)
		require(f.sign != "~" || !l.multiplies(), "~ is for sums: "+f.text)
		l.to = &residue{name: name, by: l, wide: f.sign == ":=", loose: f.sign == "~"}
		if l.to.at, l.to.pinned = p.fixed[name]; l.to.pinned {
			l.after = slices.DeleteFunc(slices.Clone(p.list), func(k *equation) bool { return !k.reads(p.now[name]) && k.to != p.now[name] })
		}
		p.now[name], p.list, p.source = l.to, append(p.list, l), append(p.source, f)
	}
}

func (l *equation) reads(x *residue) bool {
	return x != nil && slices.ContainsFunc(l.sum, func(s addend) bool { return s.a == x || s.b == x })
}
func (l *equation) multiplies() bool {
	return slices.ContainsFunc(l.sum, func(s addend) bool { return s.b != nil })
}

// onlyBegins says that nothing reads x but the sum next, which begins with it.
func (p *lines) onlyBegins(x *residue, next *equation) bool {
	others := slices.ContainsFunc(p.list, func(l *equation) bool { return l != next && l.reads(x) })
	return !others && next.sum[0].a == x && next.sum[0].b == nil && !(&equation{sum: next.sum[1:]}).reads(x)
}

// spread changes the order, so that a product seldom waits for the one before it: the core can then overlap the two. A
// sum that begins with the last result follows at once, while that is in registers.
func (p *lines) spread() {
	var done []*equation
	var product *equation // the last, and sums that follow from it
	left, written := p.list, map[*equation]bool{nil: true}
	for len(left) > 0 {
		ready := func(l *equation) bool {
			return !slices.ContainsFunc(l.after, func(k *equation) bool { return !written[k] }) &&
				!slices.ContainsFunc(l.sum, func(s addend) bool { return !written[s.a.by] || s.b != nil && !written[s.b.by] })
		}
		var follows func(l *equation) bool
		follows = func(l *equation) bool {
			return l != nil && (l == product || slices.ContainsFunc(l.sum, func(s addend) bool {
				return s.a.by == product || s.b != nil && s.b.by == product || s.a.by != nil && !s.a.by.multiplies() && follows(s.a.by) ||
					s.b != nil && s.b.by != nil && !s.b.by.multiplies() && follows(s.b.by)
			}))
		}
		i := slices.IndexFunc(left, func(l *equation) bool {
			return len(done) > 0 && !l.multiplies() && l.sum[0].a.by == done[len(done)-1] && ready(l)
		})
		if i < 0 {
			near := left[:min(len(left), nearLines)]
			i = max(0, slices.IndexFunc(near, func(l *equation) bool { return ready(l) && (product == nil || !follows(l)) }))
		}
		require(!left[i].to.wide, "a product that waits has its place in the order")
		if done = append(done, left[i]); left[i].multiplies() {
			product = left[i]
		}
		written[left[i]], left = true, slices.Delete(slices.Clone(left), i, i+1)
	}
	p.list = done
}

const nearLines = 8

// split lets the second of two products go first and wait.
func (p *lines) split() {
	for i := len(p.list) - 1; i >= 0; i-- {
		if l := p.list[i]; len(l.sum) > 1 && l.sum[1].b != nil {
			s := l.sum[1]
			first := &equation{text: "W := " + s.a.name + "*" + s.b.name, sum: []addend{{1, s.a, s.b}}}
			first.to = &residue{name: "W", by: first, wide: true}
			l.sum[1], p.list = addend{s.c, first.to, nil}, slices.Insert(p.list, i, first)
		}
	}
}

// place puts the other values in slots of size bytes from at on, and returns the end. A slot is free for the result of
// the last line that reads it, since writer384.write stores a result behind all reads of its line.
func (p *lines) place(at, size int) (end int) {
	for _, l := range p.list {
		for _, s := range l.sum {
			if s.a.last = l; s.b != nil {
				s.b.last = l
			}
		}
	}
	var slots []*residue
	for i, l := range p.list {
		if x := l.to; !x.pinned && !x.wide {
			require(x.last != nil, "nothing reads "+l.text)
			k := slices.IndexFunc(slots, func(y *residue) bool { return slices.Index(p.list, y.last) <= i })
			if k < 0 {
				k, slots = len(slots), append(slots, nil)
			}
			slots[k], x.at = x, at+size*k
		}
	}
	p.intact()
	return at + size*len(slots)
}

// A where is the place of a value. Products that wait have one for all.
type where struct {
	at          int
	inRow, wide bool
}

func (x *residue) where() where { return where{x.at, x.inRow, x.wide} }

// intact stops the generator unless each value is still in its place where it is read, and at the end if it is pinned.
func (p *lines) intact() {
	holds := map[where]*residue{}
	there := func(x *residue) bool {
		return x == nil || holds[x.where()] == x || x.by == nil && holds[x.where()] == nil
	}
	for _, l := range p.list {
		for _, s := range l.sum {
			require(there(s.a) && there(s.b), "an operand is overwritten: "+l.text)
		}
		holds[l.to.where()] = l.to
	}
	for name := range p.fixed {
		require(there(p.now[name]) || !p.now[name].pinned, name+" is overwritten")
	}
}
