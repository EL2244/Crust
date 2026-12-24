package main

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// What [k]P in SVE2 does once is a listing of products a·b + c on elements of eight words. write puts them three to a
// row of data for Ltimes384s_run, longest path first, behind rows that form their operands.
type listing struct {
	values []*entrant
	bases  map[string]int     // names of rooms, after the registers that point there when they are filled, in bytes from {mem}
	now    map[string]blend   // the names of formulas
	placed map[string]entrant // where the next values of these names go
}

// An entrant is given, a small number, a product, or a sum after a carry.
type entrant struct {
	number  int
	base    string // a room, and bytes from it
	at      int
	r       extent
	a, b, c blend
	small   int
	done    bool
}

// A blend has multiples of values, in the order of their numbers.
type blend []portion

type portion struct {
	*entrant
	times int
}

func (s blend) by(c int) (t blend) {
	for _, x := range s {
		t = append(t, portion{x.entrant, c * x.times})
	}
	return t
}

func (s blend) less(t blend) blend { return s.and(t.by(-1)) }
func (s blend) and(t blend) (u blend) {
	for _, x := range slices.Concat(s, t) {
		if k := slices.IndexFunc(u, func(y portion) bool { return y.entrant == x.entrant }); k >= 0 {
			u[k].times += x.times
		} else {
			u = append(u, x)
		}
	}
	slices.SortFunc(u, func(x, y portion) int { return x.number - y.number })
	return slices.DeleteFunc(u, func(x portion) bool { return x.times == 0 })
}

// String names values by their numbers, for notes.
func (s blend) String() (text string) {
	for _, x := range s {
		if text += fmt.Sprintf(" %+d", x.times*max(x.small, 1)); x.small == 0 {
			text += fmt.Sprint("·v", x.number)
		}
	}
	return text
}

func (s blend) limbs() extent {
	r := between(0, 0)
	for _, x := range s {
		r = r.plus(x.r.times(between(int64(x.times), int64(x.times))))
	}
	return r
}

func (g *listing) add(v *entrant) blend {
	v.number, g.values = len(g.values), append(g.values, v)
	return blend{{v, 1}}
}

func (g *listing) given(base string, at int, r extent) blend {
	return g.add(&entrant{base: base, at: at, r: r, done: true})
}

func (g *listing) number(n int) blend {
	return g.add(&entrant{r: between(0, int64(n)), small: n, done: true})
}

// let gives values names, and into the next value of a name its place.
func (g *listing) let(names string, values ...blend) {
	if g.now == nil {
		g.now = map[string]blend{}
	}
	for i, name := range strings.Fields(names) {
		g.now[name] = values[i]
	}
}
func (g *listing) into(name, base string, at int) {
	if g.placed == nil {
		g.placed = map[string]entrant{}
	}
	g.placed[name] = entrant{base: base, at: at}
}

// run adds lines of formula.go. With = they have one product, and with ~ none. A name like _9 is that number as an element.
func (g *listing) run(text string) {
	sums := algebra[blend]{
		value: func(call, name string) blend {
			if n, err := strconv.Atoi(name[1:]); name[0] == '_' && err == nil && call == "" {
				return g.number(n)
			}
			require(call == "" && g.now[name] != nil, "no value: "+call+" "+name)
			return g.now[name]
		},
		product: func(a, b blend) blend { panic("a product too many") },
		added: func(c []int, x []blend) (sum blend) {
			for i := range x {
				sum = sum.and(x[i].by(c[i]))
			}
			return sum
		},
	}
	for _, l := range formulas(text) {
		l.knows()
		terms, v := l.terms(0), g.placed[l.names[0]]
		at := slices.IndexFunc(terms, func(t monomial) bool { return t.a != nil })
		require(len(l.names) == 1 && (l.sign == "=" && at >= 0 || l.sign == "~" && v.base == ""), "cannot write "+l.text)
		if l.sign == "~" {
			g.let(l.names[0], sums.of(terms))
			continue
		}
		t := terms[at]
		if len(terms) > 1 {
			v.c = sums.of(slices.Delete(terms, at, at+1))
		}
		delete(g.placed, l.names[0])
		g.let(l.names[0], g.product(v, sums.of(t.a).by(t.c), sums.of(t.b)))
	}
}

func (g *listing) mul(a, b blend) blend { return g.product(entrant{}, a, b) }

// The ranges of the leaf. a is moved up, with the differences of two levels of halves, so its range has to be shorter
// than 2^50.
var leafA, leafB, leafC = units(-20, 40), units(-20*16, 20*16), units(-16*16, 16*16)

func (a extent) inside(b extent) bool { return a.lo.Cmp(b.lo) >= 0 && a.hi.Cmp(b.hi) <= 0 }

// product is a·b + c, for the c and the place of to. Common factors go to b, and a factor that is too wide is carried first.
func (g *listing) product(to entrant, a, b blend) blend {
	v, k := &to, 1
	for _, s := range []*blend{&a, &b} {
		d := 0
		for _, x := range *s {
			for e := max(x.times, -x.times); e != 0; {
				d, e = e, d%e
			}
		}
		k, *s = k*d, slices.Clone(*s)
		for i := range *s {
			(*s)[i].times /= d
		}
	}
	if !a.limbs().inside(leafA) {
		a, b = b, a
	}
	if same := slices.Equal(a, b); !a.limbs().inside(leafA) {
		if a = g.carried(a); same {
			b = a
		}
	}
	if !b.by(k).limbs().inside(leafB) {
		b = g.carried(b)
	}
	v.a, v.b, v.r = a, b.by(k), sve384.fresh
	v.b.limbs().within(leafB)
	v.c.limbs().within(leafC)
	return g.add(v)
}

func (g *listing) carried(s blend) blend {
	for _, v := range g.values {
		if v.a == nil && slices.Equal(v.c, s) {
			return blend{{v, 1}}
		}
	}
	return g.add(&entrant{c: s, r: sve384.fresh})
}

// offset is the place of v in bytes from {mem}.
func (g *listing) offset(v *entrant) int {
	at, ok := g.bases[v.base]
	require(ok, "no room "+v.base)
	return at + v.at
}

func (v *entrant) needs() blend { return slices.Concat(v.a, v.b, v.c) }

// write takes room for values without a place from so many bytes behind base on.
func (g *listing) write(f *file, base string, from int) {
	require(len(g.placed) == 0, "a place is left over")
	height, users, free := map[*entrant]int{}, map[*entrant]int{}, []int{}
	for _, v := range slices.Backward(g.values) {
		for _, x := range v.needs() {
			height[x.entrant], users[x.entrant] = max(height[x.entrant], height[v]+oneIf(v.a != nil)), users[x.entrant]+1
		}
	}
	for i, v := range g.values {
		over := func(w *entrant) bool { return v.base != "" && v.base == w.base && max(v.at-w.at, w.at-v.at) < 64 }
		require((v.base != base || v.at+64 <= from) && !slices.ContainsFunc(g.values[:i], over), "the room is taken")
	}
	place := func(v *entrant) {
		if v.base == "" && len(free) == 0 {
			free, from = append(free, from), from+64
			require(from <= 4096, "no room")
		}
		if v.base == "" {
			v.base, v.at, free = base, free[0], free[1:]
			users[v] += never / 2
		}
	}
	made := func(v *entrant) {
		for _, x := range v.needs() {
			if users[x.entrant]--; users[x.entrant] == never/2 {
				free = append(free, x.at)
			}
		}
		v.done = true
	}
	ready := func(v *entrant) bool {
		return !v.done && !slices.ContainsFunc(v.needs(), func(x portion) bool { return !x.done })
	}
	given := map[int]extent{}
	for _, v := range g.values {
		if v.done && v.small == 0 {
			f.note("v%d is given at %s + %d", v.number, v.base, v.at)
			given[g.offset(v)] = v.r
		}
	}
	sveGiven = append(sveGiven, given)
	name := fmt.Sprint("Ltimes384s_list", len(sveLists))
	f.ops("address x27, "+name, "bl Ltimes384s_run")
	var rows []string
	// form has a row for two terms; a third is added by another. TestTimesSVE follows the rows on ranges.
	form := func(x blend, to int, carried bool) {
		at, times := []int{}, []int{}
		for _, t := range x {
			if t.small != 0 {
				at, times = append(at, sveOne), append(times, t.times*t.small)
			} else {
				at, times = append(at, g.offset(t.entrant)), append(times, t.times)
			}
		}
		for at, times = append(at, sveZero), append(times, 0); len(at) > 2 || times[0] != 0; {
			require((to|at[0]|at[1])&^(4095<<3) == 0 && max(times[0], -times[0], times[1], -times[1]) < 2048, "a row cannot hold it")
			last := len(at) <= 3
			rows = append(rows, fmt.Sprintf("%#x", uint64(1|oneIf(carried && last)<<1|to/8<<4|at[0]/8<<16|at[1]/8<<28|times[0]&4095<<40|times[1]&4095<<52)))
			if last {
				break
			}
			at, times = append([]int{to}, at[2:]...), append([]int{1}, times[2:]...)
		}
	}
	for {
		for _, v := range g.values {
			if v.a == nil && ready(v) {
				place(v)
				rows = append(rows, fmt.Sprintf("v%d = %v, carried", v.number, v.c))
				form(v.c, g.offset(v), true)
				made(v)
			}
		}
		next := slices.DeleteFunc(slices.Clone(g.values), func(v *entrant) bool { return !ready(v) })
		if len(next) == 0 {
			sveLists = append(sveLists, append(rows, "0"))
			return
		}
		slices.SortStableFunc(next, func(v, w *entrant) int { return height[w] - height[v] })
		next = next[:min(3, len(next))]
		var places []string
		for k, v := range next {
			place(v)
			rows = append(rows, fmt.Sprintf("v%d = (%v )·(%v )%v", v.number, v.a, v.b, v.c))
			word := g.offset(v)
			for i, x := range []blend{v.a, v.b, v.c} {
				at := sveOperands + 64*(3*k+i)
				if len(x) == 0 {
					at = sveZero
				} else if len(x) == 1 && x[0].times == 1 && x[0].small == 0 {
					at = g.offset(x[0].entrant)
				} else if i == 1 && slices.Equal(x, v.a) {
					at -= 64
				} else {
					form(x, at, false)
				}
				require((at|g.offset(v))&^0xfff8 == 0, "a row cannot hold it")
				word |= at << (16*i + 16)
			}
			places = append(places, fmt.Sprintf("%#x", word))
		}
		for len(places) < 3 { // an open place repeats the last product, whose result is none of its operands
			places = append(places, places[len(places)-1])
		}
		rows = append(rows, strings.Join(places, ", "))
		for _, v := range next {
			made(v)
		}
	}
}

// sveLists has the rows of the listings, for runSVE; rows that begin with v are remarks. sveGiven has the ranges of what
// each listing finds, by place.
var sveLists, sveGiven = [][]string{}, []map[int]extent{}

const sveOne = sveNumber // u has been read

// runSVE follows the list at x27. An odd word forms s·a + t·b: from bit 4 on it has the places of the result, a and b in
// words, then s and t, twelve bits each, and bit 1 asks for a carry. Three even words have the places d, a, b and c of three
// products, in bytes. Zero is the end. All places count from {mem}.
func runSVE(f *file) {
	f.line("\tmov x29, x30\n\t.cfi_register 30, 29")
	f.ops("movi v0.16b, #0", "mov x5, #1")
	for _, at := range []int{sveZero, sveOne} {
		f.ops(fmt.Sprintf("add x4, {mem}, #%d", at), "stp q0, q0, [x4]", "stp q0, q0, [x4, #32]")
	}
	f.ops("str x5, [x4]")
	f.line("Ltimes384s_row:")
	f.ops("ldr x4, [x27]", "tbz x4, #0, Ltimes384s_places", "add x27, x27, #8")
	for i := range 3 {
		f.ops(fmt.Sprintf("ubfx x%d, x4, #%d, #12", 5+i, 4+12*i), fmt.Sprintf("add x%d, {mem}, x%[1]d, lsl #3", 5+i))
	}
	f.ops("sbfx x8, x4, #40, #12", "asr x9, x4, #52", "dup v16.2d, x8", "dup v17.2d, x9",
		"ldp q0, q1, [x6]", "ldp q2, q3, [x6, #32]", "ldp q4, q5, [x7]", "ldp q6, q7, [x7, #32]")
	for i := range 4 {
		f.op("mul z%d.d, z%[1]d.d, z16.d", i)
	}
	for i := range 4 {
		f.op("mla z%d.d, p0/m, z%d.d, z17.d", i, 4+i)
	}
	f.op("tbz x4, #1, Ltimes384s_formed")
	carry48(f)
	f.line("Ltimes384s_formed:")
	f.ops("stp q0, q1, [x5]", "stp q2, q3, [x5, #32]", "b Ltimes384s_row")
	f.line("Ltimes384s_places:")
	f.ops("cbz x4, Ltimes384s_done", "ldp x5, x6, [x27, #8]", "add x27, x27, #24", fmt.Sprintf("add x7, {mem}, #%d", svePlaces))
	for i := 0; i < 12; i += 2 {
		for j := range 2 {
			f.ops(fmt.Sprintf("ubfx x%d, x%d, #%d, #16", 8+j, 4+i/4, 16*(i%4+j)), fmt.Sprintf("add x%d, {mem}, x%[1]d", 8+j))
		}
		f.op("stp x8, x9, [x7, #%d]", 8*i)
	}
	// Eight bytes of text are asked for with each byte of rows. The last requests pass the end of the routine, by less than
	// a page (TestTimesSVE); their addresses are public, and a request does not fault.
	f.note("A rare call finds the text in memory only, and cores drop requests that come all at once.")
	f.ops("address x8, Ltimes384s_list0", "sub x8, x27, x8", "adr x9, Ltimes384s_limb", "add x9, x9, x8, lsl #3", "prfm pldl2keep, [x27, #256]")
	for k := range 8 {
		f.op("prfm pldl2keep, [x9, #%d]", 64*k)
	}
	f.line("Ltimes384s_three:")
	threeSVE(f)
	f.op("b Ltimes384s_row")
	f.line("Ltimes384s_done:\n\tmov x30, x29\n\t.cfi_restore 30\n\tret")
}

// threeSVE is the leaf: d = a·b + c three times, for the addresses d, a, b and c at svePlaces.
func threeSVE(f *file) {
	p := &plan{order: "three384c", pace: sve384.paces[0], to: sveScratch}
	lanes, words := p.sides()
	place := func(k, operand int) *planned {
		x := &planned{address: true}
		p.load(fmt.Sprintf("ldr x@, [{mem}, #%d]", svePlaces+32*k+8*operand), []*planned{x}, nil)
		return x
	}
	ranges := []extent{{}, leafA, leafB, leafC}
	pair := func(operand int) factor {
		x := lanes.together(place(0, operand), place(1, operand), 8, ranges[operand])
		return func(i int) *planned { return x[i] }
	}
	single := func(operand int) factor {
		at := place(2, operand)
		return func(i int) *planned {
			x := &planned{extent: ranges[operand]}
			p.load(fmt.Sprintf("ldr x@, [x@, #%d]", 8*i), []*planned{x}, operands, at)
			return x
		}
	}
	a, b, c, d := pair(1), pair(2), lanes.park(eight(pair(3))...), single(3)
	third := words.product384(single(1), single(2), false, func(k int, w *planned) *planned { return words.add(w, d(k)) })
	two := lanes.product384(a, b, false, func(k int, w *planned) *planned { return lanes.add(w, c(k)) })
	lanes.apart(allWithin(two, sve384.fresh), place(0, 0), place(1, 0))
	to := place(2, 0)
	for k, x := range allWithin(third, sve384.fresh) {
		p.store(fmt.Sprintf("str x@, [x@, #%d]", 8*k), operands, x, to)
	}
	p.write(f)
}

// The table is odd-63-scaled of the catalogue, without its last factors. A point at the scale F is (x·F², 2y·F³), and l is
// twice the numerator of its tangent.
const (
	// 3P = 2P + P (tpl-noz-6m2s), and P = (x1, n1) at the same scale F3
	tripleSVE = `n ~ 2*y; zz = z*z; z4 = zz*zz; l = 6*x*x - 6*z4
		A = l*l; g = n*n; Q = 4*x*g; G = 4*g*g; D ~ A - 3*Q
		s = 2*l*D + 4*G; DD = D*D; h = 4*D*DD; x1 = 4*Q*DD
		x = s*s - 2*x1 - h; n1 = 4*G*h; nD = 4*n*D; F3 = nD*z
		w ~ x1 - x; n = -2*s*w - n1; wh = 2*w*(w + h); l = 2*s*n + wh`
	// A doubling multiplies the scale by 2n, and there the point that it began with is (Q, −2G).
	doubleSVE = `g = n*n; A = l*l; Q = 4*x*g; G = 4*g*g; D ~ A - 3*Q; DD = D*D
		n = (D + l)*(D + l) + 2*G - DD - A; x ~ A - 2*Q`
	// the next l, from A, DD and l of the doubling
	tangentSVE = "nn = n*n; l = (n + l)*(n + l) + 2*DD - A - nn"
	// P and 3P go to the scale F12 of 12P, where 6P is already. In n3, Q6 … the number is the multiple that was doubled.
	to12SVE = `to12 = 4*n3*n6; ww = to12*to12; x3 = 4*Q3*g6; ng = n6*g6; n3 = 16*G3*ng
		x1 = x1*ww; www = to12*ww; n1 = n1*www; F12 = F3*to12`
	// 1, 3, 24 and 48 at F15 = F12·to48·r, where to48 leads from 12P to 48P and r has the three differences
	to15SVE = `H1 ~ Q6 - x1; H2 ~ x12 - x1; H3 ~ x12 - x3; to48 = 4*n12*n24; H12 = H1*H2; r = 2*H12*H3; to15 = to48*r
		r2 = r*r; f2 = to15*to15; r3 = r*r2; f3 = to15*f2
		N24 = -2*G24*r3; N48 = n*r3; X24 = Q24*r2; X48 = x*r2; N1 = n1*f3; N3 = n3*f3; X1 = x1*f2; X3 = x3*f2
		F15 = F12*to15; cH3 = to48*H3; X12 = x12*f2`
	// c − j, for nc and nj at the old scale, and lam the ratio of the scales over the difference of x there
	differenceSVE = "m = lam*(nc + nj); X = m*m - Xc - Xj; N = 2*m*(Xj - X) + Nj"
)

// oddMultiples writes, for P = (x/z², y/z³), the multiple j as N = 2y·f³ and X = x·f², 64(j − 1) bytes behind {a}, and f.
// TestOddMultiples checks every entry.
func oddMultiples(g *listing, x, y, z blend) {
	g.let("x y z", x, y, z)
	g.run(tripleSVE)
	of := func(name string, j int) blend { return g.now[fmt.Sprint(name, j)] }
	for _, c := range []int{3, 6, 12, 24} {
		g.let(fmt.Sprintf("x%d n%[1]d", c), g.now["x"], g.now["n"])
		g.run(doubleSVE)
		if g.let(fmt.Sprintf("g%d Q%[1]d G%[1]d", c), g.now["g"], g.now["Q"], g.now["G"]); c < 24 {
			g.run(tangentSVE)
		}
	}
	g.run(to12SVE)
	g.run(to15SVE)
	entry := func(j int) { // N, then X
		g.into("N", "{a}", 64*(j-1))
		g.into("X", "{a}", 64*j)
	}
	// sums gives c + j and c − j at the new scale, at which X, N and Xc are.
	sums := func(last bool, X, N map[int]blend, c, j int, nc, nj blend) {
		for _, s := range []int{-1, 1} {
			if g.let("nc nj Xj Nj", nc, nj.by(s), X[j], N[j].by(s)); last {
				entry(c - s*j)
			}
			g.run(differenceSVE)
			X[c-s*j], N[c-s*j] = g.now["X"], g.now["N"]
		}
	}
	px, pn := map[int]blend{1: of("X", 1), 3: of("X", 3)}, map[int]blend{1: of("N", 1), 3: of("N", 3)}
	g.run("lam = cH3*H2; Xc = Q6*f2")
	sums(false, px, pn, 6, 1, of("G", 6).by(-2), of("n", 1))
	g.run("lam = cH3*H1; Xc ~ X12")
	sums(false, px, pn, 12, 1, of("n", 12), of("n", 1))
	g.run("lam = to48*H12")
	sums(false, px, pn, 12, 3, of("n", 12), of("n", 3))
	// 24 ± 1 … 7 and 48 ± 1 … 15, and all at f = F15·to63, twice the product of the twelve differences.
	centre, off := func(i int) int { return 24 + 24*min(i/4, 1) }, func(i int) int { return 2*i + 1 - 8*min(i/4, 1) }
	var H []blend
	for i := range 12 {
		H = append(H, of("X", centre(i)).less(px[off(i)]))
	}
	// tree gives the product of all, and then for each that of the others and of what lies outside.
	var tree func(v []blend) (blend, func(outside blend) []blend)
	tree = func(v []blend) (blend, func(blend) []blend) {
		if len(v) == 1 {
			return v[0], func(outside blend) []blend { return []blend{outside} }
		}
		a, left := tree(v[:len(v)/2])
		b, right := tree(v[len(v)/2:])
		return g.mul(a, b), func(outside blend) []blend {
			if outside == nil {
				return append(left(b), right(a)...)
			}
			return append(left(g.mul(outside, b)), right(g.mul(outside, a))...)
		}
	}
	all, others := tree(H)
	lam := others(nil)
	g.let("all", all)
	g.run("to63 ~ 2*all; f2 = to63*to63; f3 = to63*f2")
	X, N := map[int]blend{}, map[int]blend{}
	for j := 1; j < 16; j += 2 {
		g.let("x n", px[j], pn[j])
		entry(j)
		g.run("N = n*f3; X = x*f2")
		X[j], N[j] = g.now["X"], g.now["N"]
	}
	g.run("K24 = X24*f2; K48 = X48*f2")
	for i := range 12 {
		g.let("lam Xc", lam[i], of("K", centre(i)))
		sums(true, X, N, centre(i), off(i), of("N", centre(i)), pn[off(i)])
	}
	g.into("f", "{mem}", sveScale)
	g.run("f = F15*to63")
}
