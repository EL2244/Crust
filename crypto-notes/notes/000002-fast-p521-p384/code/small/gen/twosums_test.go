package main

import (
	"math/big"
	"math/bits"
	"math/rand"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
)

var lastNumber = regexp.MustCompile(`#(0x[0-9a-f]+|\d+)\]?$`)

// high is the upper word of the signed product, and rounded is what sqrdmulh makes of it.
func high(x, y int64) int64 {
	h, _ := bits.Mul64(uint64(x), uint64(y))
	return int64(h) - x>>63&y - y>>63&x
}

func rounded(x, y int64) int64 {
	low, carry := bits.Add64(uint64(x*y), 1<<62, 0)
	return (high(x, y)+int64(carry))<<1 | int64(low>>63)
}

// interpret computes one lane of a plan, and fails if a value leaves its extent.
func interpret(t *testing.T, p *plan, value map[*planned]int64) {
	memory := map[any]int64{}
	for _, s := range p.list {
		var in [3]int64
		for i, x := range s.in {
			in[i] = value[x]
		}
		a, b, c, n := in[0], in[1], in[2], uint64(0)
		if m := lastNumber.FindStringSubmatch(s.text); m != nil {
			n, _ = strconv.ParseUint(m[1], 0, 64)
		}
		if strings.Contains(s.text, "lsl #") {
			b <<= n
		} else if strings.Contains(s.text, "asr #") {
			b >>= n
		}
		var r int64
		switch name := strings.Fields(s.text)[0]; name {
		case "stp": // of split
			if s.places[0] != scratchAt+int(n) {
				t.Fatal("another place than ", s.text)
			}
			continue
		case "str":
			memory[s.places[0]] = a
			continue
		case "ldpsw":
			continue // the test has set both
		case "ldr":
			r = memory[s.places[0]]
		case "mov", "movi":
			r = a | int64(n)
		case "add", "adr":
			r = a + b
		case "sub":
			r = a - b
		case "neg":
			r = -a
		case "shl", "lsl":
			r = a << n
		case "asr":
			r = a >> n
		case "ushr":
			r = int64(uint64(a) >> n)
		case "ssra":
			r = a + b>>n
		case "and":
			r = a & (b | int64(n))
		case "orr":
			r = a | b
		case "trn1":
			r = a&(1<<32-1) | b<<32
		case "ubfiz":
			r = a & (1<<n - 1) << 32
		case "sbfx":
			from, _ := strconv.Atoi(strings.TrimSuffix(strings.Split(s.text, "#")[1], ", "))
			r = a << (64 - n - uint64(from)) >> (64 - n)
		case "mul":
			r = a * b
		case "smulh":
			r = high(a, b)
		case "sqrdmulh":
			r = rounded(a, b)
		case "mla":
			r = a + b*c
		case "madd":
			r = a*b + c
		case "sqrdmlah":
			r = a + rounded(b, c)
		default:
			t.Fatal("no rule for ", s.text)
		}
		value[s.out[0]] = r
		if e, x := s.out[0].extent, big.NewInt(r); e.lo != nil && (x.Cmp(e.lo) < 0 || x.Cmp(e.hi) > 0) {
			t.Fatalf("%s gives %#x, outside [%#x, %#x]", s.text, r, e.lo, e.hi)
		}
	}
}

// someLimbs returns values up to most in size: at the ends, anywhere, or without low bits.
func someLimbs(random *rand.Rand, value map[*planned]int64, s *side, n int, r extent, most int64) (x []*planned) {
	kind := random.Intn(4)
	for range n {
		v := random.Int63n(2*most+1) - most
		switch kind {
		case 0:
			v = most * int64(2*random.Intn(2)-1)
		case 1:
			v = most
		case 2:
			v -= v % (1 << 44)
		}
		x = append(x, &planned{extent: r, vector: s.vector})
		between(v, v).within(r)
		value[x[len(x)-1]] = v
	}
	return x
}

func valueOf(value map[*planned]int64, x []*planned, width int) *big.Int {
	sum := new(big.Int)
	for k, limb := range x {
		sum.Add(sum, new(big.Int).Lsh(big.NewInt(value[limb]), uint(width*k)))
	}
	return sum
}

// The products are right, and the extents hold what they stand for. The ranges are those of tests/field_test.c.
func TestTwoSums(t *testing.T) {
	random := rand.New(rand.NewSource(1))
	p521 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 521), big.NewInt(1))
	for _, c := range []struct {
		field sveField
		p     *big.Int
		width int
		most  int64
	}{{sve384, p384, 48, 5 << 46}, {sve521, p521, 58, 1<<57 + 128}} {
		for i := range 2000 {
			lanes, words := new(plan).sides()
			s, value := []*side{lanes, words}[i%2], map[*planned]int64{}
			a, b := someLimbs(random, value, s, c.field.limbs, c.field.loose, c.most), someLimbs(random, value, s, c.field.limbs, c.field.loose, c.most)
			var got []*planned
			if i%4 < 2 {
				got = c.field.product(s, s.park(a...), s.park(b...))
			} else {
				b, got = a, c.field.square(s, s.park(a...))
			}
			interpret(t, s.plan, value)
			off := new(big.Int).Mul(valueOf(value, a, c.width), valueOf(value, b, c.width))
			if off.Sub(off, valueOf(value, got, c.width)).Mod(off, c.p).Sign() != 0 {
				t.Fatal("wrong product in ", c.field.name)
			}
		}
	}
	for range 500 { // the way back to limbs in NEON
		_, s := new(plan).sides()
		value := map[*planned]int64{}
		s.split(s.squareColumns521(s.park(someLimbs(random, value, s, 9, sve521.loose, 1<<57+128)...)), region{"x1", 0})
		interpret(t, s.plan, value)
	}
}

// joined expects the limbs that tests/field_test.c gives to P-521 in NEON.
func TestJoined(t *testing.T) {
	for _, sign := range []int64{-2, 2} {
		_, s := new(plan).sides()
		value, w := map[*planned]int64{}, s.joined(region{"x1", 0}, 2, "a")
		for i, load := range s.list[1:10] {
			value[load.out[0]], value[load.out[1]] = sign*(1<<28+64), sign*(1<<(28-oneIf(i == 8))+64)
			for _, x := range load.out {
				between(value[x], value[x]).within(x.extent)
			}
		}
		s.list = s.list[1:]
		interpret(t, s.plan, value)
		w[8].within(between(-1<<57-1<<37, 1<<57+1<<37))
	}
}

// An extent has the least and the largest result.
func TestExtents(t *testing.T) {
	for i := range 7 * 7 * 7 * 7 {
		a, b := between(int64(i%7-4), int64(i%7+i/7%7-4)), between(int64(i/49%7-4), int64(i/49%7+i/343-4))
		for name, c := range map[string]struct {
			got extent
			of  func(x, y int64) int64
		}{
			"plus":    {a.plus(b), func(x, y int64) int64 { return x + y }},
			"times":   {a.times(b), func(x, y int64) int64 { return x * y }},
			"negated": {a.negated(), func(x, _ int64) int64 { return -x }},
			"up":      {a.up(2), func(x, _ int64) int64 { return 4 * x }},
			"down":    {a.down(1), func(x, _ int64) int64 { return x >> 1 }},
		} {
			lo, hi := int64(999), int64(-999)
			for x := a.lo.Int64(); x <= a.hi.Int64(); x++ {
				for y := b.lo.Int64(); y <= b.hi.Int64(); y++ {
					lo, hi = min(lo, c.of(x, y)), max(hi, c.of(x, y))
				}
			}
			if c.got.lo.Int64() != lo || c.got.hi.Int64() != hi {
				t.Fatal(name, a, b)
			}
		}
	}
	if (extent{}).plus(between(0, 0)).lo != nil || between(0, 0).plus(extent{}).lo != nil {
		t.Error("a sum with a wrapped value has ends")
	}
}

// An address stays in its register when values are spilled, and a word waits for the vector that it is part of.
func TestPlan(t *testing.T) {
	p, text := new(plan), []string{}
	lanes, words := p.sides()
	lanes.put(lanes.get(0, extent{}), 16)
	at, x := p.pointer(0), []*planned{}
	for k := range 40 {
		x = append(x, words.get(24+8*k, extent{}))
	}
	for _, v := range x {
		words.put(v, 512)
	}
	p.store("str xzr, [x@]", nil, at)
	p.link()
	if _, waits := p.list[3].after[p.list[1]]; !waits {
		t.Error("a load is scheduled before a store")
	}
	p.assign(&file{print: func(_ *file, op string) string { text = append(text, op); return "" }}, p.list)
	spill := "str " + strings.Fields(text[2])[1]
	if len(text) == len(p.list) || slices.ContainsFunc(text, func(op string) bool { return strings.HasPrefix(op, spill) }) {
		t.Error("nothing is spilled, or the address is")
	}
}

// text finds the words that an instruction touches, and link copies a value that is changed and read again.
func TestText(t *testing.T) {
	p := new(plan)
	lanes, words := p.sides()
	words.put(words.power(3), scratchAt+40)
	p.text(nil, func(f *file) { f.ops("ldp q0, q1, [x1, #32]", "str q0, [x1, #32]", "str d1, [x1, #16]") })
	words.get(scratchAt+40, between(0, 0))
	for i, want := range [][]int{{32, 40, 48, 56}, {32, 40}, {16}} {
		if !slices.EqualFunc(p.list[2+i].places, want, func(got any, at int) bool { return got == scratchAt+at }) {
			t.Error(p.list[2+i].text, p.list[2+i].places)
		}
	}
	p.list = nil
	x := lanes.power(9)
	sum := lanes.add(lanes.addDown(x, lanes.power(5), 2), x)
	lanes.put(sum, 0)
	p.write(&file{print: func(*file, string) string { return "" }})
	value := map[*planned]int64{}
	interpret(t, p, value)
	if value[sum] != 2<<9+8 {
		t.Error("the copy is wrong")
	}
}

// The checks stop the generator.
func TestStops(t *testing.T) {
	lanes, words := new(plan).sides()
	word := func(lo, hi int64) *planned { return &planned{extent: between(lo, hi)} }
	column := func(by int) twoSums { return words.term(twoSums{}, words.raise(word(-9, 9), by), word(-9, 9)) }
	text := func(ops ...string) func() {
		return func() { new(plan).text(nil, func(f *file) { f.ops(ops...) }) }
	}
	swapped := func(i int) func() { // a constant, its store, a load of it, and a store of that
		_, s := new(plan).sides()
		s.put(s.power(3), 0)
		s.put(s.get(0, between(8, 8)), 8)
		s.link()
		replay(s.list)
		s.list[i], s.list[i+1] = s.list[i+1], s.list[i]
		return func() { replay(s.list) }
	}
	woven := func(ops ...string) func() {
		f := &file{print: func(_ *file, op string) string { return op }}
		return func() { weave(f, func(f *file) { f.ops(ops...) }) }
	}
	walk := func(body func(w *walk384)) func() {
		w := &walk384{f: &file{print: func(*file, string) string { return "" }}, place: map[string]int{"a": 1, "b": 2, "c": 2},
			columns: map[string][2]int{"x": {0, 0}}}
		w.begin("a")
		return func() { body(w) }
	}
	address := &planned{address: true}
	for name, wrong := range map[string]func(){
		"stores": func() {
			_, s := new(plan).sides()
			x := s.power(3)
			s.put(x, 0)
			s.put(x, 0)
			s.link()
			replay([]*instr{s.list[0], s.list[2], s.list[1]})
		},
		"no ends": func() { words.put(&planned{}, 8); words.get(8, between(0, 1)) },
		"second": func() {
			words.store("", words.places(16), word(0, 1), word(0, 2), address)
			words.get(16, between(0, 1))
		},
		"offset":  text("ldr q0, [x1, #4*16]"),
		"odd":     text("ldr q0, [x1, #4]"),
		"bytes":   woven("stp x1, x2, [sp, #16]", "ldr x3, [sp, #24]", "add x4, x3, x3"),
		"flags":   woven("adc x1, x2, x3\n\tadds x1, x1, x1"),
		"group":   woven("ldr x1, [x2]\n\tadd x1, x1, x1"),
		"label":   func() { weave(nil, func(f *file) { f.line("L:") }) },
		"ngc":     woven("ngc x1, x2\n\tadds x1, x1, x1"),
		"branch":  woven("b.cs L\n\tadds x1, x1, x1"),
		"byte":    woven("stur x1, [sp, #16]\n\tstrb w1, [sp, #24]"),
		"hex":     woven("stur x1, [sp, #16]\n\tstur x1, [sp, #0x18]"),
		"moves":   woven("stur x1, [sp, #16]\n\tstr x1, [sp], #16"),
		"single":  woven("stur x1, [sp, #16]\n\tldr s31, [sp, #16]"),
		"x29":     woven("ldr x1, [x29, #8]"),
		"sp":      woven("add x7, sp, #16"),
		"dropped": func() { new(plan).text(nil, func(f *file) { f.line("L:") }) },
		"after a load": func() {
			words.put(word(0, 2), scratchAt+24)
			words.text(nil, func(f *file) { f.op("ldr d0, [x1, #24]") })
			words.get(scratchAt+24, between(0, 1))
		},
		"halves": func() {
			words.store("stp w@, w@", words.places(32), word(0, 1), word(0, 1))
			words.get(32, between(0, 1))
		},
		"element": func() {
			_, s := new(plan).sides()
			s.store("", operands, word(0, 1))
			s.load("", []*planned{word(0, 1)}, operands)
		},
		"across":  func() { words.put(word(0, 1), 44) },
		"row":     func() { inRow(8, 0) },
		"cpu":     func() { layout("FASTP_NONE") },
		"column":  walk(func(w *walk384) { w.sum("a", "a", "+ x") }),
		"to":      walk(func(w *walk384) { w.single("x", "a", "a") }),
		"gone":    walk(func(w *walk384) { w.single("b", "a", "a"); w.single("c", "a", "a"); w.single("a", "b", "b") }),
		"early":   walk(func(w *walk384) { w.single("a", "b", "b") }),
		"lost":    walk(func(w *walk384) { w.place["d"] = 1; w.single("d", "a", "a"); w.end("") }),
		"loose":   walk(func(w *walk384) { w.run("b ~ 2*a") }),
		"three":   walk(func(w *walk384) { w.run("a, b, c = a*a, a*a, a*a") }),
		"mixed":   walk(func(w *walk384) { w.run("b = a*a + a") }),
		"scaled":  walk(func(w *walk384) { w.run("b = 2*a*a") }),
		"minus":   walk(func(w *walk384) { w.run("b = -a") }),
		"sign":    walk(func(w *walk384) { w.sum("b", "a", "* a") }),
		"below":   func() { between(-1, 0).within(between(0, 0)) },
		"above":   func() { between(0, 1).within(between(0, 0)) },
		"wrapped": func() { extent{}.fits() },
		"least":   func() { between(-1<<63, 0).fits() },
		"add":     func() { words.add(word(0, 1<<62), word(0, 1<<62)) },
		"sub":     func() { words.sub(word(-1<<62, 0), word(0, 1<<62)) },
		"shl":     func() { words.shl(word(0, 1), 63) },
		"addUp":   func() { words.addUp(word(0, 1<<62), word(0, 1<<61), 1) },
		"adr":     func() { lanes.addUp(word(0, 0), word(0, 0), 4) },
		"addDown": func() { words.addDown(word(0, 1<<63-1), word(0, 2), 1) },
		"term":    func() { words.term(column(3), words.raise(word(0, 1), 4), word(0, 1)) },
		"join":    func() { words.join(column(3), column(4)) },
		"less":    func() { words.less(column(3), column(4)) },
		"rest":    func() { words.rest(words.join(column(1), column(1))) },
		"get":     func() { words.put(word(0, 2), 0); words.get(0, between(0, 1)) },
		"room":    func() { new(plan).room(fieldAt - scratchAt + 1) },
		"store":   text("movi v0.16b, #0", "str q0, [sp, #0]"),
		"load":    text("ldr q0, [x2, #0]"),
		"name":    text("movi v0.16b, #{n}"),
		"word":    text("movi v0.16b, #0", "add x0, x0, x0"),
		"half":    text("movi v0.16b, #0", "add w0, w0, w0"),
		"mov":     text("movi v0.16b, #0", "mov v1.16b, v0.16b"),
		"unset":   text("add v0.2d, v1.2d, v1.2d"),
		"operand": swapped(0),
		"passed":  swapped(1),
	} {
		func() {
			defer func() {
				if _, stopped := recover().(string); !stopped {
					t.Error(name, " goes through")
				}
			}()
			wrong()
		}()
	}
	between(0, 1).within(between(0, 1))
	between(-1<<63+1, 1<<63-1).fits()
	new(plan).room(fieldAt - scratchAt)
}
