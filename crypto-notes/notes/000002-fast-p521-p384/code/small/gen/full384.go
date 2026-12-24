package main

import (
	"cmp"
	"crypto/elliptic"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
)

// Formulas (formula.go) on P-384 in six full words (chapter 9), for times384.go and a64comb384.go. A sum with products is
// reduced once, to at most p; one behind ~ fills any six words, and a product that waits has twelve. Two values of one
// form are made in lanes (a64comb384.go). A line behind | does not read the line before, so its products are woven into
// that reduction.
type lines384 struct {
	*plan
	loom
	frame    struct{ spare, spareEnd, spills, spillsEnd, row, out, aligned int } // places from sp on; row holds an address
	home     map[string]site                                                     // where names lie before and after
	given    map[string]*element384                                              // pairs that are there, in tests
	now      map[string]*element384
	spare    []int                                                           // places in the frame for other names
	last     func(w []fullWord, top, extra fullWord, negate bool) []fullWord // reduce, but in tests
	line     int
	haste    int               // 1 or 2, for speed alone
	cuts     []int             // where chains of carries begin in the list
	follows  map[*instr]*instr // the instruction whose carry is read
	flags    *instr
	constant map[uint64]fullWord // those made for the line at hand
}

type fullWord = *planned // nil is zero

// A site is so many bytes from sp, from a register, or from the address that lies at row in the frame (base "").
type site struct {
	base string
	at   int
}

type class int

const (
	tight class = iota // at most p
	loose              // any six words
	wide               // twelve words
	withH              // y + H, with 2H = 2^384 − p − 1: the complement stands for −y
)

// An element384 is a value. Its words are in registers for the first line that reads it, and are loaded after that.
type element384 struct {
	w      []fullWord
	kind   class
	most   *big.Int
	at     site
	reader int
	stores []*instr
	loaded bool
	pair   *pair384 // of a result of lanes, whose words lie at at
	lane   int
}

var (
	prime384 = elliptic.P384().Params().P
	over384  = new(big.Int).Sub(power2(384), prime384) // δ
	lift384  = new(big.Int).Rsh(over384, 1)            // H
)

func power2(n int) *big.Int          { return new(big.Int).Lsh(big.NewInt(1), uint(n)) }
func ones(n int) *big.Int            { return new(big.Int).Sub(power2(n), big.NewInt(1)) }
func sumOf(x, y *big.Int) *big.Int   { return new(big.Int).Add(x, y) }
func timesOf(x, y *big.Int) *big.Int { return new(big.Int).Mul(x, y) }

// Instructions

func (m *lines384) put(text string, results int, in ...fullWord) fullWord {
	s, name := &instr{pipe: pipeWord}, strings.Fields(text)[0]
	pieces := strings.Split(text, "x@")
	s.text = pieces[0]
	for i, rest := range pieces[1:] {
		if i < results {
			s.out = append(s.out, &planned{})
		} else if x := in[i-results]; x == nil {
			s.text += "xzr" + rest
			continue
		} else {
			s.in = append(s.in, x)
		}
		s.text += "x@" + rest
	}
	if slices.Contains([]string{"mul", "umulh"}, name) {
		s.pipe = pipeMul
	}
	if slices.Contains([]string{"adcs", "sbcs", "adc", "sbc", "csel", "csinv"}, name) {
		require(m.flags != nil, "no carry for "+text)
		m.follows[s] = m.flags
	}
	if m.follows[s] != nil || name == "adds" || name == "subs" {
		s.places, m.flags = []any{"flags"}, s
	}
	m.add(s)
	return append(s.out, nil)[0]
}

func (m *lines384) op(name string, x, y fullWord) fullWord { return m.put(name+" x@, x@, x@", 1, x, y) }
func (m *lines384) shift(name string, x fullWord, n int) fullWord {
	if x == nil {
		return nil
	}
	return m.put(fmt.Sprintf("%s x@, x@, #%d", name, n), 1, x)
}

// joined is x + (y << n) for x < 2^n, cut to a word.
func (m *lines384) joined(x, y fullWord, n int) fullWord {
	if x == nil {
		return m.shift("lsl", y, n)
	} else if y == nil {
		return x
	}
	return m.put(fmt.Sprintf("orr x@, x@, x@, lsl #%d", n), 1, x, y)
}

func (m *lines384) number(c uint64) fullWord {
	if m.constant[c] == nil && c != 0 {
		m.constant[c] = m.put(fmt.Sprintf("mov x@, #%#x", c), 1)
	}
	return m.constant[c]
}

func (m *lines384) numbers(x *big.Int) func(int) fullWord {
	return func(i int) fullWord { return m.number(new(big.Int).Rsh(x, uint(64*i)).Uint64()) }
}

// chain adds or subtracts n words, which are made as they are needed, and leaves the carry in the flag. Low words to
// which nothing is added stay as they are.
func (m *lines384) chain(name string, n int, x, y func(int) fullWord) (r []fullWord) {
	m.cuts = append(m.cuts, len(m.list))
	for i := range n {
		a, b := x(i), y(i)
		if name == "add" && (a == nil || b == nil) && i < n-1 {
			r = append(r, cmp.Or(a, b))
			continue
		}
		r = append(r, m.op(name+"s", a, b))
		name = withCarry(name)
	}
	return r
}

func withCarry(name string) string {
	if name[0] == 'a' {
		return "adc"
	}
	return "sbc"
}

// fits is a chain whose last carry is known, and is dropped.
func (m *lines384) fits(name string, n int, x, y func(int) fullWord) []fullWord {
	r := m.chain(name, n, x, y)
	last := m.list[len(m.list)-1]
	last.text, m.flags = strings.Replace(last.text, "cs ", "c ", 1), nil
	return r
}

func listOf(w ...fullWord) func(int) fullWord {
	return func(i int) fullWord { return append(w[:len(w):len(w)], make([]fullWord, 13)...)[i] }
}

// masked gives δ or p if the carry is as said, and else zero.
func (m *lines384) masked(x *big.Int, carry bool) func(int) fullWord {
	mask := m.put("csinv x@, xzr, xzr, "+[]string{"cs", "cc"}[oneIf(carry)], 1)
	return m.under(x, mask)
}

func (m *lines384) under(x *big.Int, mask fullWord) func(int) fullWord {
	half := m.shift("lsr", mask, 32)
	if x == over384 {
		return listOf(m.op("sub", nil, half), half, m.shift("lsr", mask, 63))
	}
	return listOf(half, m.shift("lsl", mask, 32), m.shift("lsl", mask, 1), mask, mask, mask)
}

// Products

// rows adds, for each word of b, the low halves of the products in one chain and the high halves in another. A row and
// the six words that stand are below 2^448, so the top word takes both carries.
func (m *lines384) rows(a, b func(int) fullWord) (out []fullWord) {
	var t []fullWord
	for i := range 6 {
		m.cuts = append(m.cuts, len(m.list))
		half := func(name string) func(int) fullWord { return func(j int) fullWord { return m.op(name, a(j), b(i)) } }
		top := half("umulh")(5)
		if i == 0 {
			for j := range 6 {
				t = append(t, half("mul")(j))
			}
		} else {
			t = m.chain("add", 6, listOf(t...), half("mul"))
			m.cuts = m.cuts[:len(m.cuts)-1]
			top = m.op("adc", top, nil)
		}
		u := m.chain("add", 5, listOf(t[1:]...), half("umulh"))
		out, t = append(out, t[0]), append(u, m.op("adc", top, nil))
	}
	return append(out, t...)
}

// pairs is start plus the sum of a[i]·a[j] over i < j, in layers of products that do not overlap, from the middle out.
// A layer is a word or two wider than what stands, and its top word is at most 2^64 − 2, so nothing leaves it.
func (m *lines384) pairs(a, start func(int) fullWord) []fullWord {
	w := make([]fullWord, 12)
	for _, layer := range [][][2]int{{{2, 3}}, {{1, 3}, {2, 4}}, {{1, 2}, {1, 4}, {3, 4}}, {{0, 2}, {0, 4}, {1, 5}, {3, 5}},
		{{0, 1}, {0, 3}, {0, 5}, {2, 5}, {4, 5}}} {
		at, n := layer[0][0]+layer[0][1], 2*len(layer)
		product := func(k int) fullWord { return m.op([]string{"mul", "umulh"}[k%2], a(layer[k/2][0]), a(layer[k/2][1])) }
		if w[at] = start(at); n == 2 && w[at] == nil {
			w[at], w[at+1] = product(0), product(1)
			continue
		}
		require(w[at+n-1] == nil, "a layer does not reach above what stands")
		copy(w[at:], m.fits("add", n, listOf(w[at:]...), product))
	}
	w[0] = start(0)
	return w
}

func (m *lines384) diagonal(a func(int) fullWord) func(int) fullWord {
	return func(k int) fullWord { return m.op([]string{"mul", "umulh"}[k%2], a(k/2), a(k/2)) }
}

// twice doubles by shifts, which leave the flags alone. The result is a word longer.
func (m *lines384) twice(w func(int) fullWord) func(int) fullWord {
	return func(i int) fullWord {
		if i == 0 {
			return m.shift("lsl", w(0), 1)
		}
		return m.joined(m.shift("lsr", w(i-1), 63), w(i), 1)
	}
}

// fold is low + x·δ + 2^192·(extra − x[3]) in six words and the flag, for a small x[3]. With y = 2^64 and e = 2^32·x,
// x·δ = x + y²·x + (y − 1)·e.
func (m *lines384) fold(low, x []fullWord, extra fullWord) []fullWord {
	t := m.chain("add", 5, listOf(low...), listOf(x[0], x[1], x[2], x[1], x[2]))
	last, e := m.op("adc", x[3], nil), []fullWord{m.shift("lsl", x[0], 32)}
	for i := range 3 {
		e = append(e, m.joined(m.shift("lsr", x[i], 32), x[i+1], 32))
	}
	u := m.fits("sub", 5, listOf(t[0], e[0], e[1], e[2], e[3]), listOf(e...))
	v := m.fits("add", 3, listOf(u[2:]...), listOf(x[0], extra))
	return append(u[:1:1], m.chain("add", 5, listOf(t[1], t[2], t[3], t[4], low[5]), listOf(u[1], v[0], v[1], v[2], last))...)
}

// reduce gives ±(w + 2^768·top + 2^384·(extra − top − 1)) modulo p, at most p, for top < 8. extra has one more than the
// sum asks for, which the second fold turns into δ. So the six words and the carry come to v + δ with v ≡ the sum, and
// v < 2p as the second x is below 2^193: they are v − p with a carry, or v + δ without. v is not negative: the low six
// words and 2^384·(extra − top) are at least 2^384 − p = δ even if an element was subtracted, the first fold only adds
// to them, and the second leaves a number below 2^384 alone and adds δ at least to what it takes from a larger one.
func (m *lines384) reduce(w []fullWord, top, extra fullWord, negate bool) []fullWord {
	t := m.fold(w[3:9], append(w[9:12:12], top), extra)
	high := m.op("adc", nil, nil)
	mark("folded", "", slices.Concat(w[:3], t, []fullWord{high}))
	r := m.fold(slices.Concat(w[:3], t[:3]), append(t[3:6:6], high), high)
	if negate {
		return m.fits("sub", 6, m.masked(prime384, true), listOf(r...))
	}
	return m.fits("sub", 6, listOf(r...), m.masked(over384, false))
}

// Values

// words gives the words of a value, for one use.
func (m *lines384) words(name string) func(int) fullWord {
	v := m.now[name]
	require(v != nil, "no value "+name)
	if v.pair != nil {
		return m.settled(v)
	}
	if v.w != nil && (v.reader == 0 || v.reader == m.line) {
		v.reader = m.line
		return listOf(v.w...)
	}
	require(v.w == nil || v.at.base != "", name+" was not kept")
	v.loaded = true
	w, row := make([]fullWord, 6+6*oneIf(v.kind == wide)), fullWord(nil)
	return func(i int) fullWord {
		if i < len(w) && w[i] == nil {
			if v.at.base == "" && row == nil {
				row = m.move("ld", site{"sp", m.frame.row}, nil, &planned{})[0].out[0]
			}
			w[i&^1], w[i|1] = &planned{}, &planned{}
			m.move("ld", site{v.at.base, v.at.at + 8*(i&^1)}, row, w[i&^1], w[i|1])
			if i|1 == 11 {
				w[11] = m.put(veil384, 1, w[11])
			}
		}
		return listOf(w...)(i)
	}
}

// move loads or stores a word or two. Pairs reach 504 bytes.
func (m *lines384) move(how string, at site, row fullWord, w ...fullWord) (made []*instr) {
	if len(w) == 2 && at.at > 504 {
		return append(m.move(how, at, row, w[0]), m.move(how, site{at.base, at.at + 8}, row, w[1])...)
	}
	s, base := &instr{pipe: pipeLoad, out: w}, at.base
	if how == "st" {
		s.pipe, s.out, s.in = pipeStore, nil, w
	}
	if row != nil {
		s.in, base = []fullWord{row}, "x@"
	}
	s.text = fmt.Sprintf("%s%c x@%s, [%s, #%d]", how, "rp"[len(w)-1], strings.Repeat(", x@", len(w)-1), base, at.at)
	for k := range w {
		s.places = append(s.places, site{at.base, at.at + 8*k})
	}
	m.add(s)
	return []*instr{s}
}

// linear gives a sum of elements as one. Only the first may be loose: a carry or a borrow is worth δ, and with a second
// operand of at most p one correction is enough. A sum that has to be tight loses p unless it is below that.
func (m *lines384) linear(sum []monomial, lax bool) (func(int) fullWord, class) {
	w, kind := listOf(), tight
	for n, x := range sum {
		require(x.a == nil && x.call == "", "not an element")
		y := m.words(x.name)
		if n == 0 && x.c == 1 {
			w, kind = y, m.now[x.name].kind
			continue
		}
		require(m.now[x.name].kind == tight && kind <= loose && x.c*x.c == 1, x.name+" is no second operand")
		if x.c < 0 {
			r := m.chain("sub", 6, w, y)
			w = listOf(m.fits("sub", 6, listOf(r...), m.masked(over384, false))...)
		} else if r := m.chain("add", 6, w, y); lax || kind == loose {
			w, kind = listOf(m.fits("add", 6, listOf(r...), m.masked(over384, true))...), loose
		} else {
			top := m.op("adc", nil, nil)
			mark("sum", "", append(slices.Clone(r), top))
			less := m.chain("sub", 6, listOf(r...), m.numbers(prime384))
			m.put("sbcs xzr, x@, xzr", 0, top)
			mark("both", "", slices.Concat(r, []fullWord{top}, less))
			for i := range r {
				r[i] = m.put("csel x@, x@, x@, cc", 1, r[i], less[i])
			}
			w = listOf(r...)
		}
		mark([]string{"tight", "loose"}[kind], "", several(6, w))
	}
	return w, kind
}

func several(n int, w func(int) fullWord) (r []fullWord) {
	for i := range n {
		r = append(r, w(i))
	}
	return r
}

// call knows half, tight, unh, which takes H off, and raise, which adds it.
func (m *lines384) call(name, operand string) *element384 {
	a := m.words(operand)
	if name == "tight" { // six words are below 2p
		less := m.chain("sub", 6, a, m.numbers(prime384))
		mark("both", "", slices.Concat(several(6, a), []fullWord{nil}, less))
		return &element384{w: several(6, func(i int) fullWord { return m.put("csel x@, x@, x@, cc", 1, a(i), less[i]) })}
	}
	require(slices.Contains([]string{"half", "unh", "raise"}, name), "no such call: "+name)
	require(m.now[operand].kind == []class{tight, withH}[oneIf(name == "unh")], name+" does not take "+operand)
	switch name {
	case "half": // an odd number gets p
		s := m.chain("add", 6, a, m.under(prime384, m.put("sbfx x@, x@, #0, #1", 1, a(0))))
		s = append(s, m.op("adc", nil, nil))
		return &element384{w: several(6, func(i int) fullWord { return m.put("extr x@, x@, x@, #1", 1, s[i+1], s[i]) })}
	case "unh":
		return &element384{w: m.fits("sub", 6, a, m.numbers(lift384))}
	}
	return &element384{w: m.fits("add", 6, a, m.numbers(lift384)), kind: withH}
}

// products writes all of a line up to its reduction, which it returns if there is one.
func (m *lines384) products(sign string, terms []monomial) (v *element384, rest func() []fullWord) {
	multiplies := slices.ContainsFunc(terms, func(x monomial) bool { return x.a != nil })
	require(sign != ":=" || multiplies, "nothing waits")
	if x := terms[0]; len(terms) == 1 && x.c == 1 && x.call != "" && sign == "=" {
		return m.call(x.call, x.name), nil
	}
	require(!slices.ContainsFunc(terms, func(x monomial) bool { return x.call != "" }), "a call stands alone")
	isWide := func(x monomial) bool {
		require(x.a != nil || m.now[x.name] != nil, "no value "+x.name)
		return x.a == nil && m.now[x.name].kind == wide
	}
	if !multiplies && !slices.ContainsFunc(terms, isWide) {
		w, kind := m.linear(terms, sign == "~")
		return &element384{w: several(6, w), kind: kind}, nil
	}
	require(sign != "~", "products are reduced")
	// The sum has twelve words and top times 2^768. A leading minus is taken out, to the end of the reduction.
	negate, bound := terms[0].c < 0, new(big.Int)
	var sum []fullWord
	var top fullWord
	gather := func(w func(int) fullWord, most *big.Int) {
		if bound = sumOf(bound, most); sum == nil {
			sum = several(12, w)
		} else if bound.BitLen() <= 768 {
			sum = m.fits("add", 12, listOf(sum...), w)
		} else {
			sum = m.chain("add", 12, listOf(sum...), w)
			top = m.op("adc", top, nil)
		}
	}
	factor := func(x []monomial) (func(int) fullWord, *big.Int) {
		w, kind := m.linear(x, true)
		require(kind <= loose, "not a factor")
		return w, []*big.Int{prime384, ones(384)}[kind]
	}
	halves := false
	product := func(x monomial) {
		a, most := factor(x.a)
		b, other := factor(x.b)
		rows := m.rows(a, b)
		if !halves {
			mark("product", "", rows)
		}
		gather(listOf(rows...), timesOf(most, other))
	}
	isSquare := func(x monomial) bool {
		return len(x.b) == 1 && len(x.a) == 1 && x.a[0].name == x.b[0].name && x.a[0].c == 1 && x.b[0].c == 1 && x.b[0].call == ""
	}
	pick := func(ok func(monomial) bool) (x monomial, found bool) {
		if i := slices.IndexFunc(terms, ok); i >= 0 {
			x, found = terms[i], true
			terms = slices.Delete(terms, i, i+1)
		}
		return x, found
	}
	for i := range terms {
		terms[i].c *= 1 - 2*oneIf(negate)
	}
	square, hasSquare := pick(isSquare)
	require(!hasSquare || square.c == 1, "a multiple of a square")
	if x, ok := pick(func(x monomial) bool { return x.a != nil && x.c == 2 }); ok { // 2ab + c²: the halves are summed, then doubled
		most := new(big.Int)
		if hasSquare {
			var c func(int) fullWord
			c, most = factor(square.a)
			most = timesOf(most, most)
			gather(listOf(m.pairs(c, listOf())...), new(big.Int).Rsh(most, 1))
		}
		halves = true
		product(x)
		halves = false
		w := m.twice(listOf(sum...))
		if top, bound = m.joined(w(12), top, 1), sumOf(sumOf(bound, bound), big.NewInt(1)); hasSquare {
			m.now[square.a[0].name].reader = -1
			sum = m.chain("add", 12, w, m.diagonal(m.words(square.a[0].name)))
			top = m.op("adc", top, nil)
		} else {
			sum = several(12, w)
		}
		mark("product", "", append(slices.Clone(sum), top))
	} else if hasSquare { // a² + 2v: v joins the half of the square
		c, most := factor(square.a)
		start := listOf()
		most = timesOf(most, most)
		if v, ok := pick(func(x monomial) bool { return x.a == nil && x.c == 2 }); ok {
			require(m.now[v.name].kind == tight, "twice a loose element")
			start, most = m.words(v.name), sumOf(most, sumOf(prime384, prime384))
		}
		require(most.BitLen() <= 768, "a square does not fit")
		gather(listOf(m.fits("add", 12, m.twice(listOf(m.pairs(c, start)...)), m.diagonal(c))...), most)
		mark("product", "", sum)
	}
	for x, ok := pick(func(x monomial) bool { return x.a != nil }); ok; x, ok = pick(func(x monomial) bool { return x.a != nil }) {
		require(x.c == 1, "a multiple of a product")
		product(x)
	}
	if sign == ":=" {
		require(top == nil && len(terms) == 0 && !negate, "not a wide value")
		return &element384{w: sum, kind: wide, most: bound}, nil
	}
	for x, ok := pick(isWide); ok; x, ok = pick(isWide) {
		require(x.c == 1, "a multiple of a wide value")
		gather(m.words(x.name), m.now[x.name].most)
	}
	// Carries of elements go to extra. One element may be subtracted as it is; others are taken from p first.
	extra, below := m.number(1), false
	if top != nil {
		extra = m.shift("add", top, 1)
	}
	for _, x := range terms {
		w, name := m.words(x.name), "add"
		require(m.now[x.name].kind == tight || x.c > 0 && m.now[x.name].kind == loose, x.name+" cannot be added")
		if x.c < -1 || x.c < 0 && below {
			x.c, w = -x.c, listOf(m.fits("sub", 6, m.numbers(prime384), w)...)
		}
		if x.c == 2 {
			w = m.twice(w)
			extra = m.op("add", extra, w(6))
		} else if x.c < 0 {
			name, below = "sub", true
		}
		require(x.c*x.c == 1 || x.c == 2, "a multiple of an element")
		sum = append(m.chain(name, 6, listOf(sum...), w), sum[6:]...)
		extra = m.op(withCarry(name), extra, nil)
	}
	require(bound.BitLen() <= 771 && len(terms) < 4, "a sum is too large")
	return &element384{}, func() []fullWord { return m.last(sum, top, extra, negate) }
}

// piece cuts what was written from the given place on out of the list, by chains.
func (m *lines384) piece(from int) (chains [][]*instr) {
	for _, cut := range slices.Backward(append([]int{from}, m.cuts...)) {
		if cut >= from && cut < len(m.list) {
			chains, m.list = append(chains, slices.Clone(m.list[cut:])), m.list[:cut]
		}
	}
	m.cuts = nil
	slices.Reverse(chains)
	return chains
}

// A record384 is a line with the classes and places of its names, for the tests and the proofs.
type record384 struct {
	Piece, Line, Writes string
	Reads               []string
	names               []string
	kinds               []class
	kind                class
	from                []site
	to                  site
	kept                bool
	pairs               map[string]*element384 // of a line in lanes
}

var records384 []record384

// record notes what a line finds.
func (m *lines384) record(line formulaLine) (r record384) {
	r.Line = line.text
	for _, name := range line.reads() {
		if x := m.now[name]; x != nil && !slices.Contains(r.names, name) {
			r.names, r.kinds, r.from = append(r.names, name), append(r.kinds, x.kind), append(r.from, x.at)
			r.Reads = append(r.Reads, fmt.Sprint(name, " ", x.kind, " ", x.at))
		}
	}
	return r
}

// readIn says whether the lines read the name before they set it.
func readIn(name string, lines []formulaLine) bool {
	for _, line := range lines {
		if slices.Contains(line.reads(), name) {
			return true
		} else if slices.Contains(line.names, name) {
			return false
		}
	}
	return false
}

// A loom holds what has been cut out of the list: the reduction of the line pending, the chains that go beside it, and
// the lines in lanes, which follow.
type loom struct {
	reduction, beside [][]*instr
	pending           string
	lanes             []*instr
	waiting           []formulaLine
}

// weave puts all that back. With haste 2 the reduction ends halfway through the other chains.
func (m *lines384) weave() {
	for i, j := 0, 0; i < len(m.reduction) || j < len(m.beside); {
		if i*len(m.beside) <= m.haste*j*len(m.reduction) && i < len(m.reduction) {
			m.list, i = append(m.list, m.reduction[i]...), i+1
		} else {
			m.list, j = append(m.list, m.beside[j]...), j+1
		}
	}
	m.list, m.loom = append(m.list, m.lanes...), loom{}
}

const veil384 = "eor x@, x@, #0x5555555555555555"

// settle gives the value its name and stores it. Places are handed on after the last line that reads them. A wide
// value that is not kept has one reader, and no place. One that is kept lies with alternate bits of its top word flipped:
// that of a square is often small, and then has the form of an address (chapter 13).
func (m *lines384) settle(name string, v *element384, later []formulaLine) {
	for other, x := range m.now {
		if x.at.base == "sp" && x.at != m.home[other] && x.pair == nil && !readIn(other, m.waiting) && (other == name || !readIn(other, later)) {
			m.spare = append(m.spare, x.at.at)
			slices.Sort(m.spare)
			delete(m.now, other)
		}
	}
	require(!readIn(name, m.waiting), "the lanes have yet to read "+name)
	if v.at, v.loaded = m.home[name]; !v.loaded && v.kind != wide {
		v.at, m.spare = site{"sp", m.spare[0]}, m.spare[1:]
	}
	for i := 0; i < len(v.w) && v.at.base != ""; i += 2 {
		w := slices.Clone(v.w[i : i+2])
		if i == 10 {
			w[1] = m.put(veil384, 1, w[1])
		}
		v.stores = append(v.stores, m.move("st", site{v.at.base, v.at.at + 8*i}, nil, w...)...)
	}
	m.now[name] = v
}

// onWords writes a line in general registers, and returns its value.
func (m *lines384) onWords(line formulaLine, later []formulaLine) *element384 {
	name, woven := line.names[0], line.has("|")
	require(!woven || !slices.Contains(line.reads(), m.pending), "cannot write "+line.text)
	for _, w := range m.waiting {
		require(!woven || !slices.ContainsFunc(line.reads(), func(x string) bool { return slices.Contains(w.names, x) }), "the lanes are not done: "+line.text)
	}
	if !woven {
		m.weave()
	}
	from, r := len(m.list), m.record(line)
	m.heading(line.text)
	v, rest := m.products(line.sign, line.terms(0))
	if rest != nil {
		m.beside = append(m.beside, m.piece(from)...)
		m.weave()
		from = len(m.list)
		v.w = rest()
	}
	m.settle(name, v, later)
	if rest != nil {
		m.reduction, m.pending = m.piece(from), name
	} else {
		m.beside = append(m.beside, m.piece(from)...)
	}
	r.kind, r.to, r.kept, r.Writes = v.kind, v.at, v.loaded, fmt.Sprint(v.kind, " ", v.at)
	records384 = append(records384, r)
	mark([]string{"tight", "loose", "wide", "withH"}[v.kind], name, v.w)
	return v
}

// write puts down the lines. kinds names the inputs and results that are not tight, and busy the registers to be kept.
func (m *lines384) write(f *file, text string, kinds map[string]class, busy ...int) {
	mark("write", fmt.Sprint(strings.ReplaceAll(strings.TrimSpace(text), "\n\t", "; "), " ## ", m.home, " ## ", kinds), nil)
	m.haste = max(m.haste, 1)
	m.plan = &plan{from: m.frame.spills, to: m.frame.spillsEnd, busy: busy, pace: pace{issue: 1}, neon: true, aligned: m.frame.aligned} // no passes: the order stays
	m.idle = slices.DeleteFunc([]int{0, 1, 3, 27, 28, 29}, func(r int) bool { return slices.Contains(busy, r) })
	m.now, m.follows, m.spare = map[string]*element384{}, map[*instr]*instr{}, steps(m.frame.spare, 48, (m.frame.spareEnd-m.frame.spare)/48)
	maps.Copy(m.now, m.given)
	for name, at := range m.home {
		m.now[name] = &element384{kind: kinds[name], most: ones(768), at: at}
	}
	if m.last == nil {
		m.last = m.reduce
	}
	var made []*element384
	lines := formulas(text)
	for n, line := range lines {
		names, later := line.names, lines[n+1:]
		if line.knows("|"); len(names) == 1 {
			m.line, m.constant = n+1, map[uint64]fullWord{}
			v := m.onWords(line, later)
			_, kept := m.home[names[0]]
			require(!kept || v.kind == kinds[names[0]] || readIn(names[0], later), names[0]+" is not left as it should be")
			made = append(made, v)
			continue
		}
		by := func(lanes bool) bool {
			some := slices.DeleteFunc(slices.Clone(later), func(l formulaLine) bool { return (len(l.names) > 1) != lanes })
			return readIn(names[0], some) || readIn(names[1], some)
		}
		from := len(m.list)
		m.heading(line.text)
		records384 = append(records384, m.inLanes(line, by(false), by(true)))
		m.jobs = append(m.jobs, slices.Clone(m.list[from:]))
		m.lanes, m.list, m.waiting = append(m.lanes, m.list[from:]...), m.list[:from], append(m.waiting, line)
	}
	m.weave()
	m.list = slices.DeleteFunc(m.list, func(s *instr) bool { // stores that nothing loads
		return slices.ContainsFunc(made, func(v *element384) bool { return !v.loaded && slices.Contains(v.stores, s) })
	})
	m.plan.write(f)
	m.carries()
}

// carries looks at what link has kept: each carry comes from the instruction that was to give it. replay has checked
// that the instructions on the flags keep this order.
func (m *lines384) carries() {
	var flags *instr
	for _, s := range m.list {
		if require(m.follows[s] == nil || m.follows[s] == flags, "a carry is lost: "+s.text); slices.Contains(s.places, any("flags")) {
			flags = s
		}
	}
}
