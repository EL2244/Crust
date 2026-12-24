package main

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"
)

// P-384 in general registers, for cores with quick products of words (FASTP_PAIRS) and without SVE2. Elements, tables
// and the reduction are those of c/p384.c: residues below p in six words. Nothing but elements is stored.
// TestWords384 follows the text of the routines: no carry is lost, and results are below p.

// rowWords384 adds a[j]·by, for j from the given one on, to t from word j on: the low halves in one chain of carries, the
// high halves in another. It sets t[6], and all words if fresh. Six words plus a·by are below 2^448, so t[6] takes both
// carries.
func rowWords384(f *file, t, a []string, by string, from int, fresh bool, u []string) {
	f.note("a row: %s times (%s), into %s to %s", by, listed(a[from:6]), t[from], t[6])
	chainOf := func(mul string, up, to int) {
		op := "adds"
		for j := from; j < to; j++ {
			f.op("%s %s, %s, %s", mul, u[j%len(u)], a[j], by)
			f.op("%s %s, %[2]s, %s", op, t[j+up], u[j%len(u)])
			op = "adcs"
		}
		f.op("adc %s, %[1]s, xzr", t[6])
	}
	f.op("umulh %s, %s, %s", t[6], a[5], by)
	if fresh {
		for j := from; j < 6; j++ {
			f.op("mul %s, %s, %s", t[j], a[j], by)
		}
	} else {
		chainOf("mul", 0, 6)
	}
	if from < 5 {
		chainOf("umulh", 1, 5)
	}
}

// foldWords384 is fold of c/p384.c, which has the identity; TestWords384 has the bounds. It adds h·δ + bias·2^192 to t[0]
// to t[5], for h = (t[6], t[7], t[8], h3), and leaves the carry in the flag. One of h3 and bias is zero. e is scratch of
// five words.
func foldWords384(f *file, t, e []string, h3 string, bias int) {
	h := t[6:9]
	also := ""
	if bias != 0 {
		also = fmt.Sprintf(", and %d at %s", bias, t[3])
	}
	f.note("fold: to the six words %s to %s, h·δ = h + y²·h + (y − 1)·e for h = (%s %s), y = 2^64, e = 2^32·h%s",
		t[0], t[5], listed(h), h3, also)
	f.note("h, and the top of y²·h")
	chain(f, "add", t[:5], t, []string{h[0], h[1], h[2], h[1], h[2]})
	f.op("adc %s, %s, xzr", e[4], h3)
	f.note("e, then (y − 1)·e, from word 1 on in %s to %s", e[0], e[3])
	f.op("lsl %s, %s, #32", e[0], h[0])
	for i, above := range []string{h[1], h[2], h3} { // quicker than extr on V1 and M4
		f.op("lsr %s, %s, #32", e[i+1], h[i])
		if above != "xzr" {
			f.op("orr %s, %[1]s, %s, lsl #32", e[i+1], above)
		}
	}
	chain(f, "sub", []string{t[0], e[0], e[1], e[2]}, []string{t[0], e[0], e[1], e[2]}, e)
	f.op("sbc %s, %[1]s, xzr", e[3])
	f.note("the rest of y²·h and of h, then all into the six words")
	h3AndBias := h3
	if bias != 0 {
		h3AndBias = h[1] // done with
		f.op("mov %s, #%d", h3AndBias, bias)
	}
	chain(f, "add", e[1:3], e[1:], []string{h[0], h3AndBias})
	f.op("adc %s, %[1]s, xzr", e[3])
	chain(f, "add", t[1:6], t[1:], e)
}

// addP384 adds p to t if the carry flag is clear and the word top, above t, is zero. With top = 1 the flag has to be clear.
// After a subtraction a clear flag is a borrow.
func addP384(f *file, t, e []string, top, when string) {
	f.note("plus p %s: the mask, then the words of p under it", when)
	f.op("sbc %s, %s, xzr", e[0], top)
	f.op("lsr %s, %s, #32", e[1], e[0])
	f.op("lsl %s, %s, #32", e[2], e[0])
	f.op("lsl %s, %s, #1", e[3], e[0])
	chain(f, "add", t[:6], t, []string{e[1], e[2], e[3], e[0], e[0], e[0]})
}

// The registers of this field: t collects a product, a holds a factor, and sums take x and y.
var words384 = struct{ t, a, by, u, x, y []string }{xs(4, 12), xs(16, 6), xs(23, 2), xs(25, 2), xs(4, 6), xs(10, 6)}

// arithmetic384Words writes the routines that the units call. They keep x0 to x3.
func arithmetic384Words(f *file) {
	a, u, x, y := words384.a, words384.u, words384.x, words384.y
	unit(f, "", "The product of the elements at x1 and x2, to x0: mul of p384.c. The twelve words grow in x4 to x15, in rows of low and",
		"of high halves. The store comes last, so the result may replace a factor. These routines keep x0 to x3 and the vector",
		"registers, and may change the registers from x4 to x26 that units may, and the flags.")
	f.line("Lsingle384w:")
	words(f, "ld", a, "{a}", 0)
	words(f, "ld", words384.by, "{b}", 0)
	rowWords384(f, words384.t, a, words384.by[0], 0, true, u)
	f.line("Lsingle384w_rows:")
	rowsWords384(f)
	f.line("Lreduce384w:")
	reduceWords384(f)
	words(f, "st", x, "{d}", 0)
	f.op("ret")
	unit(f, "", "The square of the element at x1, to x0: sqr of p384.c.")
	f.line("Lsquare384w:")
	squareWords384(f)
	f.op("b Lreduce384w")

	unit(f, "", "The sum and the difference of the elements in x4 to x9 and x10 to x15, in the first: add and sub of p384.c.")
	f.line("Lplus384w:")
	chain(f, "add", x, x, y)
	f.op("adc %s, xzr, xzr", u[0])
	f.line("Lbelow384w:")
	f.note("minus p")
	f.op("mov %s, #0xffffffff", a[0])
	f.op("mov %s, #0xffffffff00000000", a[1])
	f.op("mov %s, #-2", a[2])
	f.op("mov %s, #-1", a[3])
	chain(f, "sub", x, x, []string{a[0], a[1], a[2], a[3], a[3], a[3]})
	addP384(f, x, a, u[0], "if the sum was below p")
	f.op("ret")
	f.line("Lminus384w:")
	chain(f, "sub", x, x, y)
	addP384(f, x, a, "xzr", "if the difference is negative")
	f.op("ret")
}

// A walk384 writes a loop on named elements that lie near each other. x0 points to the first of the state. The
// routines leave no general register free, so pointers to columns wait in the frame. It stops the generator if
// an element is read from a place that holds another, and names each element beside its address.
type walk384 struct {
	f       *file
	place   map[string]int    // elements from d on
	columns map[string][2]int // x8 or x9, and elements from the pointer in it on
	at      int
	last    string         // what x4 to x9 hold
	holds   map[int]string // what was last written to a place
	state   []string       // what a turn hands to the next
}

// begin opens the loop on the elements named, with x0 at the first. end checks that they are there again, and
// closes the loop.
func (w *walk384) begin(state ...string) {
	w.f.op("add {d}, {d}, #%d // &%s", w.offset(state[0]), state[0])
	w.at, w.state, w.holds = w.place[state[0]], state, map[int]string{}
	for _, name := range state {
		w.holds[w.place[name]] = name
	}
}

func (w *walk384) end(label string) {
	for _, name := range w.state {
		w.read(name)
	}
	w.f.ops("sub {n}, {n}, #1", "cbnz {n}, "+label, "b Lnext384w")
}

// point sets a register to the address of a factor.
func (w *walk384) point(to, name string) {
	if c, ok := w.columns[name]; ok {
		w.move(to, fmt.Sprint("x", 8+c[0]), 48*c[1], name)
	} else {
		w.move(to, "{d}", w.read(name), name)
	}
}

func (w *walk384) move(to, from string, by int, name string) {
	if by < 0 {
		w.f.op("sub %s, %s, #%d // &%s", to, from, -by, name)
	} else if by > 0 || from != to {
		w.f.op("add %s, %s, #%d // &%s", to, from, by, name)
	}
}

// words loads or stores the element name, at bytes from x0.
func (w *walk384) words(how string, r []string, name string, at int) {
	w.f.op("%sp %s, %s, [{d}, #%d] // %s", how, r[0], r[1], at, name)
	words(w.f, how, r[2:], "{d}", at+16)
}

// places lists the elements by place, for the head of the unit.
func (w *walk384) places() string {
	names := slices.SortedFunc(maps.Keys(w.place), func(a, b string) int {
		return cmp.Or(w.place[a]-w.place[b], strings.Compare(a, b))
	})
	text := "Places, in elements from d on:\n *  "
	for i, name := range names {
		if i == 0 || w.place[name] != w.place[names[i-1]] {
			text += fmt.Sprintf(" [%d]", w.place[name])
		}
		text += " " + name
	}
	return text
}

func (w *walk384) offset(name string) int {
	place, ok := w.place[name]
	if !ok {
		panic("no element " + name)
	}
	return 48 * (place - w.at)
}

// read is offset for an element that is read: it has to be the last written there. write is for one that is written.
func (w *walk384) read(name string) int {
	if holds := w.holds[w.place[name]]; holds != name {
		panic("the place of " + name + " holds " + holds)
	}
	return w.offset(name)
}

func (w *walk384) write(name string) int {
	w.holds[w.place[name]], w.last = name, name
	return w.offset(name)
}

// run writes lines of formula.go, with one product or four. All sums are reduced.
func (w *walk384) run(text string) {
	inCalls(text, func(products ...string) {
		if names := strings.Fields(products[0]); len(products) == 1 {
			w.single(names[0], names[1], names[2])
		} else {
			require(len(products) == 4, "one product or four")
			w.round(products...)
		}
	}, func(to string, carry bool, first string, terms ...string) {
		require(carry, "all sums are reduced")
		for i, t := range terms {
			terms[i] = t[:1] + " " + t[1:]
		}
		w.sum(to, first, terms...)
	})
}

// round makes four products, each given as d a b.
func (w *walk384) round(products ...string) {
	w.f.note("%s", strings.Join(products, ", "))
	w.f.op("ldp x8, x9, [sp, #%d] // the columns", frameColumns)
	for k := range 4 {
		names := strings.Fields(products[k])
		w.point("x6", names[1])
		w.point("x7", names[2])
		w.move("x5", "{d}", w.offset(names[0]), names[0])
		w.f.op("str x5, [sp, #%d]", framePlaces+24*k)
		w.f.op("stp x6, x7, [sp, #%d]", framePlaces+24*k+8)
	}
	for _, product := range products {
		w.write(strings.Fields(product)[0])
	}
	w.last = ""
	w.f.op("bl Lproducts384w")
}

// single makes one product, with x0 moved to it for the time of the call.
func (w *walk384) single(to, a, b string) {
	w.f.note("%s = %s·%s", to, a, b)
	w.point("{a}", a)
	routine := "square"
	if a != b {
		routine = "single"
		w.point("{b}", b)
	}
	by := w.write(to)
	w.move("{d}", "{d}", by, to)
	w.f.op("bl L%s384w", routine)
	w.move("{d}", "{d}", -by, w.state[0])
}

// sum sets to to first plus or minus the terms. first may be in the registers already, as the result before.
func (w *walk384) sum(to, first string, terms ...string) {
	w.f.note("%s = %s %s", to, first, strings.Join(terms, " "))
	if w.last != first {
		w.words("ld", words384.x, first, w.read(first))
	}
	for _, term := range terms {
		sign, name, _ := strings.Cut(term, " ")
		w.words("ld", words384.y, name, w.read(name))
		if sign != "+" && sign != "-" {
			panic("no sign in " + term)
		}
		w.f.op("bl L%s384w", map[string]string{"+": "plus", "-": "minus"}[sign])
	}
	w.words("st", words384.x, to, w.write(to))
}

// twice384Words doubles on the limbs of pairs384, which may look like addresses. TWICE doubles public points only
// (fastp_new_comb in comb.c; tests/program_test.c), so that shows nothing secret.
func twice384Words(f *file) {
	const limbs = 8*48 - 4*64 // from d to where that unit takes d to be: its d[4] to d[7] lie over d[8] to d[13]
	w, x := xs(5, 8), words384.x
	unit(f, "from=x1 to=x2 left=x19", "TWICE: cuts d[4] to d[7] into limbs of 48 bits, over d[8] to d[13], doubles them in pairs384, and joins the limbs.")
	f.line("LTWICE384w:")
	f.ops("add {from}, {d}, #4*48", "add {to}, {d}, #8*48", "mov {left}, #4")
	f.line("Ltwice384w_cut:")
	words(f, "ld", w[:6], "{from}", 0)
	for i := range 8 {
		cutLimb(f, "x14", w, 48, i)
		f.op("str x14, [{to}, #%d]", 8*i)
	}
	f.ops("add {from}, {from}, #48", "add {to}, {to}, #64", "sub {left}, {left}, #1", "cbnz {left}, Ltwice384w_cut")
	f.op("add {d}, {d}, #%d", limbs)
	pairs384.twice(f)
	unit(f, "from=x1 to=x2", "The end of TWICE. It clears what the products use of the scratch, whose words they fill by halves.")
	f.ops("movi v0.16b, #0", fmt.Sprintf("add x1, {mem}, #%d", scratchAt))
	for at := 0; at < fourRoom; at += 32 {
		f.op("stp q0, q0, [x1, #%d]", at)
	}
	f.let("left", "x3")
	f.ops("add {from}, {d}, #4*64", fmt.Sprintf("add {to}, {d}, #%d", 4*48-limbs), "mov {left}, #4")
	f.line("Ltwice384w_join:")
	words(f, "ld", w, "{from}", 0)
	f.op("bl Ljoin384")
	for i, r := range append(x[:6:6], words384.u[0]) {
		f.op("mov %s, %s", r, w[i])
	}
	f.op("bl Lbelow384w")
	words(f, "st", x, "{to}", 0)
	f.ops("add {from}, {from}, #64", "add {to}, {to}, #48", "sub {left}, {left}, #1", "cbnz {left}, Ltwice384w_join", "b Lnext384w")
}

// stepInFours is stepInThrees with me made a turn ahead, when n is the next m.
const stepInFours = `ne = n*e; h = b - X; h = 2*h; hh = h*h; H = b + 2*X; N = w - me; r = ne - N
	rr = r*r; Hhh = H*hh; d = N*h; E = rr - Hhh
	q, eE, rE, EE = d*hh, e*E, E*r, E*E; j = q + rE; K = j + rE
	D, z, jN, e = K*d, z*EE, j*N, eE*EE; J = EE + 2*jN
	xz, b, w, me = x*z, v*z, J*K, n*e; X = xz + D`

func step384Words(f *file) {
	w := &walk384{f: f,
		place: map[string]int{"hh": 10, "N": 11, "r": 12, "h": 13, "H": 14, "z": 15, "e": 16, "X": 17, "w": 18, "b": 19, "me": 21, "ne": 22,
			"Hhh": 8, "d": 20, "rr": 9, "E": 13, "rE": 8, "q": 9, "eE": 16, "EE": 21, "j": 12, "K": 14, "jN": 8, "J": 11, "xz": 8, "D": 9},
		columns: map[string][2]int{"x": {0, 0}, "v": {0, -1}, "n": {1, 0}, "m": {1, 1}}}
	unit(f, "last=x4 size=x5", "STEP: fastp_step of formulas.c, with calls of the products of MUL, written as d a b. e·E·EE is made in that order, so m·e can", "be made a turn ahead; that of the last turn is not used. h is twice the h of",
		"fastp_step and hh = h², q = d·hh, and K is its last k. The frame has the addresses of x = a[i] and n = b[i], beside",
		"v = a[i − 1] and m = b[i + 1]. The generator checks that each read finds its value in place.", w.places())
	f.let("columns", frameColumns)
	asm(f, `
	LSTEP384w:
		sub {last}, {n}, #1
		mov {size}, #48
		madd {a}, {last}, {size}, {a}
		madd {b}, {last}, {size}, {b}
		stp {a}, {b}, [sp, #{columns}]`)
	w.begin("z", "b", "e", "X", "w")
	f.op("ldp x8, x9, [sp, #{columns}]")
	w.run("me = m*e")
	w.state = append(w.state, "me")
	f.line("Lstep384w:")
	f.op("ldp x8, x9, [sp, #{columns}]")
	w.run(stepInFours)
	f.ops("ldp x8, x9, [sp, #{columns}]", "sub x8, x8, #48", "sub x9, x9, #48", "stp x8, x9, [sp, #{columns}]")
	w.end("Lstep384w")
}

func field384Words(f *file) {
	arithmetic384Words(f)
	step := func(pointers ...string) {
		for _, p := range pointers {
			f.op("add %s, %[1]s, #48", p)
		}
	}
	four384.products(f)
	unit(f, "", "ADD and SUB.")
	for _, sum := range [][2]string{{"ADD", "plus"}, {"SUB", "minus"}} {
		each(f, sum[0], "384w", func() {
			words(f, "ld", words384.x, "{a}", 0)
			words(f, "ld", words384.y, "{b}", 0)
			f.op("bl L%s384w", sum[1])
			words(f, "st", words384.x, "{d}", 0)
			step("{d}", "{a}", "{b}")
		})
	}
	step384Words(f)
	moves(f, "384w", 6)
	scanA64(f, "384w", 6, func() { // negate of p384.c
		plus, minus := xs(8, 6), []string{"x14", "x15", "x16", "x17", "x19", "x20"} // not in use between look-ups
		f.note("zero minus the element under the mask, the element minus zero otherwise")
		words(f, "ld", plus, "{a}", 0)
		for i := range plus {
			f.op("and %s, %s, {mask}", minus[i], plus[i])
			f.op("bic %s, %[1]s, {mask}", plus[i])
		}
		chain(f, "sub", plus, plus, minus)
		addP384(f, plus, minus, "xzr", "if the difference is negative")
		words(f, "st", plus, "{a}", 0)
		step("{a}")
	})
	unit(f, "", "GET and SET copy; GET zeroes the top three words and falls into SET.")
	f.line("LGET384w:")
	words(f, "st", zeros(3), "{d}", 48)
	f.line("LSET384w:")
	vectors(f, "ld", 0, 6, "{a}", 0)
	vectors(f, "st", 0, 6, "{d}", 0)
	f.op("b Lnext384w")
}

// reduceWords384 leaves the residue of the twelve words in the first six.
func reduceWords384(f *file) {
	t, a := words384.t, words384.a
	f.note("reduce of p384.c. The first fold adds 2^384, which the second turns into δ = 2^384 − p. So the six words")
	f.note("come to v + δ for the folded value v < 2p: v − p and a carry if v ≥ p, v − p + 2^384 and none if not")
	foldWords384(f, t[3:], a, "xzr", 1)
	f.op("adc %s, xzr, xzr", a[5])
	foldWords384(f, t, a, a[5], 0)
	addP384(f, t, a, "xzr", "unless the fold has carried")
}

// rowsWords384 adds the rows after the first.
func rowsWords384(f *file) {
	t, a, by, u := words384.t, words384.a, words384.by, words384.u
	for i := 1; i < 6; i++ {
		if i%2 == 0 {
			words(f, "ld", by, "{b}", 8*i)
		}
		rowWords384(f, t[i:], a, by[i%2], 0, false, u)
	}
}

func squareWords384(f *file) {
	t, a, u := words384.t, words384.a, words384.u
	words(f, "ld", a, "{a}", 0)
	for i := range 5 {
		rowWords384(f, t[i:], a, a[i], i+1, i == 0, u)
	}
	f.note("twice that, and the squares of words")
	chain(f, "add", t[1:11], t[1:], t[1:])
	f.op("adc %s, xzr, xzr", t[11])
	f.op("mul %s, %s, %[2]s", t[0], a[0])
	op := "adds"
	for i := 1; i < 12; i++ {
		f.op("%s %s, %s, %[3]s", []string{"mul", "umulh"}[i%2], u[i%2], a[i/2])
		f.op("%s %s, %[2]s, %s", op, t[i], u[i%2])
		op = "adcs"
	}
}
