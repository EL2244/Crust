package main

import (
	"maps"
	"math/big"
	"slices"
	"strings"
	"sync"
	"testing"
)

// A shape says where the limbs of an element lie, and their ranges.
type shape struct {
	entry             string
	limbs, size, bits int // of a limb: bytes, and the bits to the next
	at                func(i int) int
	limb, result      func(i int) extent // of any element, and of one that an instruction has made
	random, open      bool               // open: the first factors are sums of two
}

func alike(r extent) func(int) extent { return func(int) extent { return r } }

var shapes = []shape{
	{"neon384", 8, 8, 48, func(i int) int { return 8 * i }, alike(sve384.loose), alike(sve384.fresh), false, false},
	{"neon521", 18, 4, 29, func(i int) int { return limbAt521(i%9) + i/9*4 }, neon521, neon521, false, false},
	{"sve384", 8, 8, 48, func(i int) int { return 8 * i }, alike(sve384.loose), alike(sve384.fresh), false, false},
	{"sve521", 9, 8, 58, func(i int) int { return 8 * i }, alike(sve521.loose), alike(sve521.fresh), false, false},
}

func (s shape) prime() *big.Int {
	if strings.HasSuffix(s.entry, "521") {
		return below(521).hi
	}
	p := below(384).hi
	return p.Sub(p, power(128)).Sub(p, power(96)).Add(p, power(32))
}

const memoryAt, programAt, stackAt = 1 << 20, 1 << 30, 1 << 40

func (s shape) address(k int) int64 { return int64(memoryAt + fieldAt + k*s.limbs*s.size) }

// fill puts unknown limbs into element k, and element reads a result. Both return its value.
func (s shape) fill(m *runner, k int) *form {
	for i := range s.limbs {
		limb := anyIn(s.limb(i))
		if s.random {
			x := new(big.Int).Rand(random, new(big.Int).Sub(limb.hi, limb.lo))
			limb = large(x.Add(x, limb.lo))
		}
		m.write(s.address(k)+int64(s.at(i)), limb, s.size)
	}
	s.result = s.limb
	return s.element(m, k)
}

func (s shape) element(m *runner, k int) *form {
	x := zero
	for i := range s.limbs {
		limb := m.read(s.address(k)+int64(s.at(i)), s.size).signed(8 * s.size)
		limb.within(s.result(i))
		x = x.add(limb.shl(s.bits * i))
	}
	return x
}

// An order is an instruction on places in the memory.
type order struct {
	name    string
	n       int
	d, a, b int64
}

// start enters the machine with a program. It may write the stack, the scratch and size bytes at each d.
func start(text, entry string, mode, size int, program ...order) *runner {
	m := newRunner(text)
	for i, x := range []int64{programAt, memoryAt, 0, 0, 0, 0} {
		m.set(xs(0, 6)[i], octets(small(x), 8))
	}
	m.set("sp", octets(small(stackAt), 8))
	m.write(memoryAt+int64(8*layout("MODE")), small(int64(mode)), 8)
	word := func(at int64) int64 { return (at - memoryAt) / 8 }
	for i, o := range program {
		m.write(int64(programAt+8*i), small(int64(code(o.name)|o.n<<8)|word(o.d)<<16|word(o.a)<<32|word(o.b)<<48), 8)
	}
	m.write(int64(programAt+8*len(program)), small(int64(code("END"))), 8)
	m.writes = func(at int64) bool {
		return stackAt-frameSize-16 <= at && at < stackAt || int64(scratchAt) <= at-memoryAt && at-memoryAt < int64(fieldAt) ||
			slices.ContainsFunc(program, func(o order) bool { return o.d <= at && at < o.d+int64(size*o.n) })
	}
	m.pc = m.label("fastp_run_" + entry)
	return m
}

var written = sync.OnceValue(func() string {
	f := new(file)
	files["aarch64"](f)
	return f.String()
})

func congruent(p *big.Int, x, y *form) {
	if !divides(p, x.sub(y)) {
		panic("another result")
	}
}

// arithmetic follows instructions on n elements each, which write over a or not: the limbs of the results are in their
// ranges, and their values right.
func (s shape) arithmetic(text string, mode, n int, over bool, names ...string) {
	var program []order
	for i, name := range names {
		program = append(program, order{name, n, s.address(9*i + 3*oneIf(over)), s.address(9*i + 3), s.address(9*i + 6)})
	}
	m, want := start(text, s.entry, mode, s.limbs*s.size, program...), map[int]*form{}
	for i, name := range names {
		first := s.fill(m, 9*i+6)
		for k := range n {
			a, b := s.wider(oneIf(strings.HasPrefix(s.entry, "sve") && name[0] == 'M')).fill(m, 9*i+3+k), first
			if k > 0 {
				b = s.fill(m, 9*i+6+k)
			}
			want[9*i+3*oneIf(over)+k] = map[string]*form{"MUL": a.mul(b), "MULBY": a.mul(first), "SQR": a.mul(a),
				"ADD": a.add(b), "SUB": a.sub(b)}[name]
		}
	}
	m.run("LEND")
	for k, x := range want {
		congruent(s.prime(), s.element(m, k), x)
	}
}

// set follows SET on a number below p, and get follows GET up to the last reduction, which takes numbers below 2p.
func (s shape) set(text string) {
	m := start(text, s.entry, 0, s.limbs*s.size, order{"SET", 1, s.address(0), memoryAt + int64(work), memoryAt})
	a := anyIn(extent{new(big.Int), s.prime()})
	for i := range 9 {
		m.write(memoryAt+int64(work+8*i), a.bits(64*i, 64*i+64), 8)
	}
	m.run("LEND")
	congruent(s.prime(), s.element(m, 0), a)
}

func (s shape) get(text string) {
	m := start(text, s.entry, 0, 0, order{"GET", 1, memoryAt + int64(work), s.address(0), s.address(1)})
	a := s.fill(m, 0)
	x := m.reduces()
	m.get("x0").within(between(memoryAt+int64(work), memoryAt+int64(work)))
	m.get("x2").within(between(memoryAt, memoryAt)) // p
	x.within(extent{new(big.Int), new(big.Int).Lsh(s.prime(), 1)}.plus(between(0, -1)))
	congruent(s.prime(), x, a)
}

// twice follows TWICE. The state that it hands on is in range after any number of turns, and a turn is twice in words.h.
func (s shape) twice(text string) {
	cpu, _ := enums(source("c/fastp.h"))
	s.doubles(text, cpu["FASTP_PAIRS"], "Ltwice521")
}

func (s shape) doubles(text string, mode int, head string) {
	m, p := start(text, s.entry, mode, 16*s.limbs*s.size, order{"TWICE", 1, s.address(0), memoryAt, memoryAt}), s.prime()
	m.forgets = p
	state := func(k int) *form { return large(s.fill(m, 4+k).sample(p)) }
	before := []*form{state(0), state(1), state(2), state(3)}
	m.loop(head)
	m.run("LEND")
	for k, x := range doubled(p, before) {
		congruent(p, large(s.element(m, 4+k).sample(p)), x)
	}
	// What one turn hands to the next, on numbers.
	m = start(text, s.entry, mode, 6*s.limbs*s.size, order{"TWICE", 3, s.address(0), memoryAt, memoryAt})
	s = s.numbers()
	before = []*form{s.fill(m, 4), s.fill(m, 5), s.fill(m, 6), s.fill(m, 7)}
	m.run("LEND")
	for k, x := range doubled(p, doubled(p, doubled(p, before))) {
		congruent(p, s.element(m, 4+k), x)
	}
}

// steps follows two turns of STEP on unknown limbs. The second finds what the first hands on.
func (s shape) steps(text string, mode int) {
	m, p := start(text, s.entry, mode, 14*s.limbs*s.size, order{"STEP", 2, s.address(0), s.address(31), s.address(40)}), s.prime()
	m.forgets = p
	get := func(k int) *form { return large(s.fill(m, k).sample(p)) }
	z, e, X, w, b := get(15), get(16), get(17), get(18), get(19)
	x := []*form{get(30), get(31), get(32)}
	s.limb = shapes[slices.IndexFunc(shapes, func(t shape) bool { return t.entry == s.entry })].limb // n is loose
	n := []*form{get(40), get(41), get(42)}
	m.run("LEND")
	v := map[string]*big.Int{"z": z.lo, "e": e.lo, "X": X.lo, "w": w.lo, "b": b.lo}
	for j := 1; j >= 0; j-- {
		v["x"], v["n"], v["m"], v["v"] = x[j+1].lo, n[j].lo, n[j+1].lo, x[j].lo
		workOut(formulas(stepInC), p, v, nil)
	}
	for k, name := range strings.Fields("z e X w b") {
		congruent(p, large(s.element(m, 15+k).sample(p)), large(v[name]))
	}
}

// fastp_step and fastp_plane_double, copied by hand from formulas.c.
const (
	stepInC = `h = b - X; H = b + 2*X; N = w - m*e; r = n*e - N; I = 2*h*h; E = r*r - 2*H*I; d = 2*N*h
		EE = E*E; k = r*E + d*I; j = k + d*I; k = 2*k; j = 2*j*N + EE; z = z*EE; w = k*j; X = x*z + k*d; E = E*EE; e = e*E; b = v*z`
	doubleInC = "u = H - s; ee = u - t; tt = t*t; g = s*ee; u = g - u*u; ee = ee*ee; H = tt*u; s = ee*g; eta = eta*u; t = u*u"
)

// doubled is a turn on σ, η, t and H.
func doubled(p *big.Int, x []*form) []*form {
	v := map[string]*big.Int{"s": x[0].sample(p), "eta": x[1].sample(p), "t": x[2].sample(p), "H": x[3].sample(p)}
	workOut(formulas(doubleInC), p, v, nil)
	return []*form{large(v["s"]), large(v["eta"]), large(v["t"]), large(v["H"])}
}

// TestByHand compares the lines that head the parts of units with those of formulas.c.
func TestByHand(t *testing.T) {
	p := shapes[1].prime()
	same := func(text, inC, names string) {
		v := map[string]*big.Int{}
		for _, name := range strings.Fields("z e X w b x n m v s eta t H") {
			v[name] = new(big.Int).Rand(random, p)
		}
		want := maps.Clone(v)
		workOut(formulas(inC), p, want, nil)
		workOut(formulas(strings.NewReplacer("σ", "s", "η", "eta").Replace(text)), p, v, nil)
		for _, name := range strings.Fields(names) {
			require(v[name].Cmp(want[name]) == 0, "another "+name)
		}
	}
	for _, text := range []string{stepInThrees, stepInLanes, stepOnColumns, "me = m*e;" + stepInFours} {
		same(text, stepInC, "z e X w b")
	}
	for _, text := range []string{twiceInLanes, "w = H - σ;" + twiceOnColumns + "; H = w + σ", "w = H - σ;" + twiceSmall + "; H = w + σ"} {
		same(text, doubleInC, "s eta t H")
	}
	stops(t, map[string]func(){
		"step":  func() { same(strings.Replace(stepInLanes, "2*jN", "jN", 1), stepInC, "z e X w b") },
		"twice": func() { same(strings.Replace(twiceInLanes, "G - ww", "G + ww", 1), doubleInC, "s eta t H") },
		"word":  func() { handOf("soon: a = b*c") },
		"left":  func() { handOf("a = b*c").done() },
	})
}

// numbers fills elements with random numbers in place of unknowns.
func (s shape) numbers() shape { s.random = true; return s }

// chain runs products on numbers, of which each has a factor at the result of the one before, or at its own.
func (s shape) chain(text string, mode int) {
	steps := []struct {
		name    string
		d, a, b int
	}{{"MUL", 2, 0, 1}, {"MUL", 3, 2, 1}, {"MULBY", 4, 0, 3}, {"SQR", 5, 4, 0}, {"MUL", 1, 0, 1}, {"MUL", 0, 1, 0},
		{"SQR", 6, 2, 6}, {"MUL", 6, 3, 4}, {"MUL", 7, 6, 6},
		{"MUL", 8, 0, 1}, {"MUL", 9, 7, 0}, {"MUL", 10, 0, 1}, {"MUL", 11, 0, 9}, {"MUL", 12, 0, 1}, {"MUL", 13, 0, 12}}
	var program []order
	for _, o := range steps {
		program = append(program, order{o.name, 1, s.address(o.d), s.address(o.a), s.address(o.b)})
	}
	m := start(text, s.entry, mode, s.limbs*s.size, program...)
	want := map[int]*form{0: s.numbers().fill(m, 0), 1: s.numbers().fill(m, 1)}
	for _, o := range steps {
		if o.name == "SQR" {
			o.b = o.a
		}
		want[o.d] = want[o.a].mul(want[o.b])
	}
	m.run("LEND")
	for k, x := range want {
		congruent(s.prime(), s.element(m, k), x)
	}
}

// reduced384 follows a routine of words384 on x (in registers), a and b. Before p is added under a mask, the words hold
// the result or that less p, and the mask tells which.
func reduced384(text, routine string, anyWords bool, want func(x, a, b *form) *form) {
	p := shapes[0].prime()
	for _, mask := range []int64{-1, 0} {
		m, in := newRunner(text), [3]*form{zero, zero, zero}
		for k := range in {
			m.set(xs(0, 3)[k], octets(small(int64(64*k)), 8))
			element := anyIn(extent{new(big.Int), p}.plus(between(0, -1)))
			for i := range 6 {
				word := element.bits(64*i, 64*i+64)
				if anyWords {
					word = anyIn(below(64))
				}
				m.write(int64(64*k+8*i), word, 8)
				in[k] = in[k].add(word.shl(64 * i))
			}
		}
		for i := range 6 {
			m.set(words384.x[i], octets(m.read(int64(8*i), 8), 8))
			m.set(words384.y[i], octets(m.read(int64(64+8*i), 8), 8))
		}
		result := func() *form {
			x := zero
			for i, r := range words384.x {
				x = x.add(m.get(r).bits(0, 64).shl(64 * i))
			}
			return x
		}
		m.set("x3", octets(small(3), 8))
		m.pc, m.writes = m.label(routine), func(at int64) bool { return anyWords && 0 <= at && at < 48 }
		for m.next("sbc"); m.lines[m.pc+1][0] != "lsr"; m.next("sbc") {
			m.step(m.lines[m.pc][0], m.lines[m.pc][1:])
			m.pc++
		}
		m.next("lsr")
		above, words := m.get(words384.a[0]).signed(64), result()
		above.within(between(-1, 0))
		whole := words.add(above.shl(384))
		whole.within(extent{new(big.Int).Neg(p), p}.plus(between(0, -1)))
		congruent(p, whole, want(in[0], in[1], in[2]))
		m.set(words384.a[0], octets(small(mask), 8))
		m.next("ret")
		result().add(m.carry.shl(384)).sub(words).within(extent{p, p}.times(between(-mask, -mask)))
		for i, r := range words384.x {
			if anyWords { // products are stored
				m.read(int64(8*i), 8).sub(m.get(r)).within(between(0, 0))
			}
		}
		for i, x := range []int64{0, 64, 128, 3} {
			m.get(xs(0, 4)[i]).within(between(x, x))
		}
	}
}

func words384Routines(text string) {
	reduced384(text, "Lplus384w", false, func(x, a, _ *form) *form { return x.add(a) })
	reduced384(text, "Lminus384w", false, func(x, a, _ *form) *form { return x.sub(a) })
	reduced384(text, "Lsquare384w", true, func(_, a, _ *form) *form { return a.mul(a) })
	reduced384(text, "Lsingle384w", true, func(_, a, b *form) *form { return a.mul(b) })
}

// wider has limbs of twice the range, or more.
func (s shape) wider(by int) shape {
	limb := s.limb
	s.limb = func(i int) extent { return limb(i).up(by) }
	return s
}

// fresh runs a loop on limbs of 64 bits, from elements that an instruction has made.
func (s shape) fresh(run func(s shape)) {
	defer func() { carried = nil }()
	carried, s.limb = s.prime(), s.result
	run(s)
}

func TestRanges(t *testing.T) {
	text := written()
	cpu, _ := enums(source("c/fastp.h"))
	for _, s := range shapes {
		s.set(text)
		s.get(text)
		for _, name := range []string{"ADD", "SUB", "MUL", "MULBY", "SQR"} {
			s.arithmetic(text, 0, 1, false, name)
			s.arithmetic(text, 0, 3, true, name)
			s.arithmetic(text, cpu["FASTP_PAIRS"], 3, true, name)
		}
		s.arithmetic(text, cpu["FASTP_PAIRS"], 1, false, "MUL", "SQR", "MULBY")
		s.arithmetic(text, cpu["FASTP_PAIRS"], 2, true, "MULBY", "MUL")
		s.chain(text, cpu["FASTP_PAIRS"])
	}
	for _, s := range shapes[:2] {
		s.open = true
		for _, mode := range []int{0, cpu["FASTP_PAIRS"]} {
			s.arithmetic(text, mode, 1, false, "MUL")
			s.arithmetic(text, mode, 2, false, "MUL")
			s.arithmetic(text, mode, 3, false, "MULBY")
		}
	}
	entry := shapes[2]
	entry.limb = alike(between(-1<<49+1, 1<<49-1)) // as Lget384 states
	entry.get(text)
}

func TestTwice(t *testing.T) {
	shapes[1].twice(written())
	shapes[1].doubles(written(), 0, "Ldouble521")
	for i, head := range map[int]string{0: "Ltwice384", 2: "Ltwice384s", 3: "Ltwice521s"} {
		shapes[i].fresh(func(s shape) { s.doubles(written(), 0, head) })
	}
}

func TestSteps(t *testing.T) {
	cpu, _ := enums(source("c/fastp.h"))
	shapes[1].steps(written(), 0)
	shapes[1].steps(written(), cpu["FASTP_PAIRS"])
	for _, i := range []int{0, 2, 3} {
		shapes[i].fresh(func(s shape) { s.steps(written(), 0) })
	}
}

func TestWords384(t *testing.T) { words384Routines(written()) }

// TestRunnerRefuses widens the limbs, or changes an instruction after a label.
func TestRunnerRefuses(t *testing.T) {
	text := written()
	changed := func(label, from, to string) string {
		before, after, _ := strings.Cut(text, "\n"+label+":")
		if !strings.Contains(after, from) {
			t.Fatal("no ", from)
		}
		return before + "\n" + label + ":" + strings.Replace(after, from, to, 1)
	}
	cpu, _ := enums(source("c/fastp.h"))
	wrong := map[string]func(){
		"carry":    func() { shapes[1].arithmetic(changed("Lsingle521", "ssra", "ushr"), 0, 1, false, "MUL") },
		"centre":   func() { shapes[1].arithmetic(changed("Lcarry521", "#0x10, lsl", "#0x0f, lsl"), 0, 1, false, "ADD") },
		"fresh":    func() { shapes[2].arithmetic(changed("LADD384s", "#48", "#47"), 0, 1, false, "ADD") },
		"set":      func() { shapes[3].set(changed("LSET521s", "#58", "#57")) },
		"quick":    func() { shapes[1].twice(changed("Ltwice521", "bif", "hint")) },
		"formula":  func() { shapes[1].twice(changed("Ltwice521", "ssra", "hint")) },
		"turn":     func() { shapes[1].twice(changed("Ltwice521", "cbnz", "add x1, x1, #8\n\tcbnz")) },
		"outside":  func() { shapes[0].arithmetic(changed("LADD384", "ldp", "str xzr, [x1]\n\tldp"), 0, 1, false, "ADD") },
		"lanes":    func() { shapes[3].arithmetic(changed("LSQR521s", "vl2", "vl1"), 0, 1, false, "SQR") },
		"inverse":  func() { inverse(changed("LINVERT_group", "v30.s[0]", "v30.s[1]")) },
		"start":    func() { inverse(changed("LINVERT_split", "add x11, x11, x11", "lsl x11, x11, #2")) },
		"twice":    func() { shapes[1].wider(1).twice(text) },
		"row":      func() { words384Routines(changed("Lsingle384w_rows", "adcs", "adds")) },
		"below":    func() { words384Routines(changed("Lsingle384w", "\n", "\n\tstur xzr, [x0, #-8]\n")) },
		"bias":     func() { words384Routines(changed("Lreduce384w", ", #1\n", ", #0\n")) },
		"p":        func() { words384Routines(changed("Lminus384w", ", #1\n", ", #2\n")) },
		"passes":   func() { lastUpdate(changed("LINVERT", "lsr x25, x25, #2", "lsr x25, x25, #1")) },
		"least":    func() { lastUpdate(changed("LINVERT_last", "#0x20, lsl", "#0x1f, lsl")) },
		"most":     func() { lastUpdate(changed("LINVERT_last", "#0x20, lsl", "#0x21, lsl")) },
		"multiple": func() { update(changed("LINVERT_group", "#0xc0, lsl", "#0x80, lsl")) },
		"limb":     func() { update(changed("LINVERT_steps", "#0xc0, lsl", "#0x80, lsl")) },
		"marker":   func() { packedSteps(changed("LINVERT_group", "#0x2000000000000000", "#0x1000000000000000")) },
		"shift": func() {
			shapes[0].arithmetic(changed("LADD384", "ldp", "neg x9, x1, lsl #1\n\tldp"), 0, 1, false, "ADD")
		},
		"reverse": func() { shapes[1].twice(strings.ReplaceAll(text, "rev64 v", "rev64 v0.16b, v0.16b\n\trev64 v")) },
		"word":    func() { shapes[0].arithmetic(changed("LADD384", "ldp", ".inst 0\n\tldp"), 0, 1, false, "ADD") },
		"label":   func() { shapes[0].arithmetic(changed("LADD384", "ldp", "b Lnowhere\n\tldp"), 0, 1, false, "ADD") },
		"length": func() {
			shapes[3].arithmetic(changed("LADD521s", "\tld", "\tmov z0.d, z0.d\n\tld"), 0, 1, false, "ADD")
		},
		"handed": func() { shapes[1].twice(changed("Ltwice521", "cbnz x3, Ltwice521", "tbnz x3, #0, Ltwice521")) },
		"waits": func() {
			shapes[1].chain(changed("Lproduct521", "#4, ne\n\tb.eq Lsingle521", "#4, ne"), cpu["FASTP_PAIRS"])
		},
		"groups": func() { inverse(changed("LINVERT", "add x25, x25, #8", "add x25, x25, #4")) },
		"public": func() { inverse(changed("LINVERT_steps", "v0.s[1]", "v0.s[2]")) },
		"bit":    func() { inverse(changed("LINVERT_steps", ", #12, LINVERT_group", ", #13, LINVERT_group")) },
		"secret": func() { inverse(changed("LINVERT_steps", "tbz x4, #12", "tbnz x4, #12")) },
		"sve step": func() {
			shapes[3].fresh(func(s shape) { s.steps(changed("Lstep521s", "sqrdmlah", "sqrdmulh"), 0) })
		},
		"wide step": func() {
			s := shapes[2]
			s.result = s.wider(2).limb
			s.fresh(func(s shape) { s.steps(text, 0) })
		},
		"neon step": func() {
			shapes[0].fresh(func(s shape) { s.steps(changed("Lstep384", "sub v0.2d", "add v0.2d"), 0) })
		},
		"neon twice": func() {
			shapes[0].fresh(func(s shape) { s.doubles(changed("Ltwice384", "smsubl", "smaddl"), 0, "Ltwice384") })
		},
		"swap": func() { packedSteps(changed("LINVERT_steps", "#0, #0, ne", "#0, #4, ne")) },
	}
	for i, s := range shapes {
		wrong[s.entry+" GET"] = func() { s.wider(2).get(text) }
		wrong[s.entry+" SUB"] = func() { s.wider([]int{13, 2, 13, 5}[i]).arithmetic(text, 0, 1, false, "SUB") }
		wrong[s.entry+" MUL"] = func() { s.wider(1+5*oneIf(i == 0)).arithmetic(text, 0, 1, false, "MUL") }
		wrong[s.entry+" SQR"] = func() { s.wider(2+4*oneIf(i == 0)).arithmetic(text, 0, 1, false, "SQR") }
	}
	stops(t, wrong)
}
