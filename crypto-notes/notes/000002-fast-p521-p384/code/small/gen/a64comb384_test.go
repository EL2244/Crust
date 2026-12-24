package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// aloneInLanes writes a line in lanes by itself. It keeps the limbs, and settles the words if the routine reads them.
func aloneInLanes(r record384) (code string, kept *pair384) {
	names := formulas(r.Line)[0].names
	f, m, kinds := &file{print: printA64, names: map[string]string{"mem": "x28"}}, &lines384{home: map[string]site{}, given: r.pairs}, map[string]class{}
	m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd, m.frame.out = 0, 96, combRoom384, 2*combRoom384, 96
	for i, name := range slices.Concat(r.names, []string{"first", "second"}) {
		m.home[name], kinds[name] = site{"x0", 48 * i}, append(r.kinds, loose, loose)[i]
	}
	text := fmt.Sprintf("%s; one, two = %s + %[2]s, %s + %[3]s", r.Line, names[0], names[1])
	if r.kind == loose {
		text += fmt.Sprintf("; first ~ %s; second ~ %s", names[0], names[1])
	}
	m.write(f, text, kinds, 0, 28)
	return f.String(), m.now[names[0]].pair
}

// followLanes writes a line in lanes alone, and follows it on all values: the limbs that it keeps and the words that it
// stores stand for the right residues. General registers then settle the words, on numbers.
func followLanes(r record384, change func(string) string) {
	const room, out = 1 << 12, 2 << 12
	line := formulas(r.Line)[0]
	code, kept := aloneInLanes(r)
	for n := range 12 {
		run, in := newRunner(change(code+"\tret\n")), map[string]*form{"H": large(lift384)}
		run.writes = func(int64) bool { return true }
		for r, at := range map[string]int64{"x0": 0, "x28": room + 4, "sp": out + 2*room} {
			run.set(r, octets(small(at), 8))
		}
		pick := func(e extent) *form { // anything, an end, or a number between
			if n == 0 {
				return anyIn(e)
			}
			size := sumOf(new(big.Int).Sub(e.hi, e.lo), big.NewInt(1))
			return large([]*big.Int{e.lo, e.hi, sumOf(e.lo, size.Rand(random, size))}[[]int{0, 1, random.Intn(3)}[min(n-1, 2)]])
		}
		for i, name := range r.names {
			if in[name] = pick(rangeOf(r.kinds[i])); n == 0 { // any six words, as limbs
				in[name] = zero
				for j := range 8 {
					limb := anyIn(below(48))
					run.write(int64(48*i+6*j), limb, 6)
					in[name] = in[name].add(limb.shl(48 * j))
				}
			} else {
				run.put(int64(48*i), tight, in[name])
			}
		}
		limbs := func(x *element384, each func(at int64, e extent) *form) (sum *form) {
			sum = zero
			for j, e := range x.pair.limbs {
				sum = sum.add(each(room+4+int64(x.pair.at+16*j+8*x.lane), e).shl(48 * j))
			}
			return sum
		}
		for name, x := range r.pairs {
			in[name] = limbs(x, func(at int64, e extent) *form { limb := pick(e); run.write(at, limb, 8); return limb })
		}
		for _, o := range run.lines[:len(run.lines)-1] {
			if n > 0 || o[1][0] != 'x' {
				run.step(o[0], o[1:])
			}
		}
		for lane := range line.names {
			want := formsOf(in).of(line.terms(lane))
			congruent(prime384, want, limbs(&element384{pair: kept, lane: lane}, func(at int64, e extent) *form {
				limb := run.read(at, 8).signed(64)
				limb.within(e)
				return limb
			}))
			if n > 0 && r.kind == loose {
				congruent(prime384, want, run.number(int64(48*(len(r.names)+lane)), loose))
			}
		}
	}
}

func formsOf(in map[string]*form) algebra[*form] {
	return algebra[*form]{func(_, name string) *form { return in[name] }, (*form).mul, func(c []int, x []*form) *form {
		sum := zero
		for i := range x {
			sum = sum.add(x[i].mul(small(int64(c[i]))))
		}
		return sum
	}}
}

// settles follows carried and settled on limbs at the ends of what fold384 leaves, so that t takes all its values.
func settles(change func(string) string) {
	var limbs [8]extent
	for j := range limbs {
		limbs[j] = sve384.fresh
	}
	p := &pair384{16, limbs}
	followLanes(record384{Line: "c, d = a, b", kind: loose, pairs: map[string]*element384{"a": {pair: p}, "b": {pair: p, lane: 1}}}, change)
}

func TestLanes384(t *testing.T) {
	same := func(s string) string { return s }
	followLines(base384A64, same)
	settles(same)
}

// combLawful checks the formulas against the law of the curve.
func combLawful(change func(string) string) {
	c, s := elliptic.P384(), residues384{"H": new(big.Int)}
	times := func(k int64) (x, y *big.Int) {
		return c.ScalarBaseMult(new(big.Int).Mod(big.NewInt(k), c.Params().N).Bytes())
	}
	row := func(k ...int64) {
		for i := range k {
			s["x"], s["y"] = times(k[i])
			s.run(fmt.Sprintf("x%d = half(x); v%[1]d = half(y)", i))
		}
	}
	is := func(k int64, x, y, z string) {
		s["x"], s["y"] = times(k)
		s.run(fmt.Sprintf("z2 = %s*%[1]s; z3 = z2*%[1]s; a = x*z2 - %s; b = y*z3 - %s", z, x, y))
		require(s[z].Sign() != 0 && s["a"].Sign()+s["b"].Sign() == 0, "another point")
	}
	row(3, 10, 100, 1000)
	s.run(change(begin384))
	is(-13, "xU", "yU", "W")
	is(-1100, "xV", "yV", "W")
	row(-7, -20, -200, -2000) // R = 1113, A = 27, B = 2200
	s.run(change(column384))
	is(-1140, "xU", "yU", "W")
	is(-3313, "xV", "yV", "W")
	s.run(change(last384))
	is(4453, "X", "Y", "Z")
}

// combRunner384 has the data of the text in its memory.
func combRunner384(text string) *runner {
	m, at := newRunner(text), int64(1<<20)
	for _, line := range strings.Split(text[strings.Index(text, "\trodata"):], "\n") {
		if words, ok := strings.CutPrefix(line, "\t.quad "); ok {
			for _, w := range strings.Split(words, ", ") {
				x, _ := new(big.Int).SetString(w, 0)
				m.write(at, large(x), 8)
				at += 8
			}
		} else if name, ok := strings.CutSuffix(line, ":"); ok {
			m.data[name] = at
		}
	}
	return m
}

// allEntries384 reads each entry of the tables in the text, and adds it up anew from its teeth.
func allEntries384(text string) {
	c, m := a64Comb384(), combRunner384(text)
	for s, set := range c.sets {
		tooth := func(u int) (x, y *big.Int) { return c.curve.ScalarBaseMult(power(set.lowest + set.columns*u).Bytes()) }
		for e := range 128 {
			half := [2]*big.Int{new(big.Int), new(big.Int)}
			for b := 95; b >= 0; b-- {
				h := half[b/48]
				h.Add(h.Lsh(h, 8), m.read(m.data[fmt.Sprint("Lcomb384_table", s)]+int64(128*b+e), 1).bits(0, 8).lo)
			}
			in := residues384{"h": half[0], "v": half[1].Sub(half[1], lift384)}
			in["x"], in["y"] = tooth(7)
			for u := range 7 {
				a, b := tooth(u)
				if e>>u&1 == 0 {
					b.Sub(prime384, b)
				}
				in["x"], in["y"] = c.curve.Add(in["x"], in["y"], a, b)
			}
			in.run("a = 2*h - x; b = 2*v - y")
			require(in["a"].Sign()+in["b"].Sign() == 0 && half[0].Cmp(prime384) < 0 && half[1].Sign() >= 0 && half[1].Cmp(prime384) < 0, "another entry")
		}
	}
}

// wholeComb384 runs the text of the routine with its tables. It lists bits 32 to 55 of each word that a store touches.
func wholeComb384(text string, k *big.Int) (upper, trace []int64) {
	m, end := combRunner384(text), 1<<16-int64(stackOf("Lfastp384_core_base_a64h_v2_large"))
	m.writes = func(at int64) bool { return 0 <= at && at < 144 || end <= at && at < 1<<16 }
	for _, r := range slices.Concat(xs(0, 30), keptVectors) {
		m.set(r, octets(zero, 8))
	}
	for r, at := range map[string]int64{"x0": 0, "x1": 144, "sp": 1 << 16} {
		m.set(r, octets(small(at), 8))
	}
	m.put(144, tight, large(k))
	m.stored = func(at int64, n int) {
		for w := at &^ 7; w < at+int64(n); w += 8 {
			if w+4 >= at && w+7 <= at+int64(n) {
				upper = append(upper, m.read(w+4, 3).bits(0, 24).lo.Int64())
			}
		}
	}
	m.pc = m.label("Lfastp384_core_base_a64h_v2_large")
	m.run("Lcomb384_end")
	s := residues384{"Z": m.number(96, tight).lo}
	s["a"], s["b"] = elliptic.P384().ScalarBaseMult(k.Bytes())
	s.run("Z2 = Z*Z; x = a*Z2; y = b*(Z*Z2)")
	require(s["Z"].Sign() != 0 && m.number(0, tight).sample(prime384).Cmp(s["x"]) == 0 && m.number(48, tight).sample(prime384).Cmp(s["y"]) == 0, "another point")
	return upper, m.trace
}

// alikeComb384 compares the traces for some scalars.
func alikeComb384(text string, scalars ...*big.Int) {
	_, first := wholeComb384(text, scalars[0])
	for _, k := range scalars[1:] {
		_, trace := wholeComb384(text, k)
		require(slices.Equal(first, trace), "another trace")
	}
}

// unlikeAddresses fails if a stored word depends on the scalar and has 16 bits at most where an address has a 1.
func unlikeAddresses(text string) {
	var upper [3][]int64
	for i := range upper {
		upper[i], _ = wholeComb384(text, new(big.Int).Rand(random, elliptic.P384().Params().N))
	}
	near := func(x int64) bool { return (x+1<<16)&(1<<24-1) < 1<<17 }
	for i, a := range upper[0] {
		b, c := upper[1][i], upper[2][i]
		require(a == b && b == c || !near(a) || !near(b) || !near(c), fmt.Sprint("word ", i, " is small"))
	}
}

func TestComb384(t *testing.T) {
	f, n := &file{print: printA64}, elliptic.P384().Params().N
	base384A64(f)
	text, any := f.String(), new(big.Int).Rand(random, n)
	combLawful(func(s string) string { return s })
	alikeComb384(text, big.NewInt(1), big.NewInt(2), sumOf(n, big.NewInt(-2)), sumOf(n, big.NewInt(-1)), any)
	allEntries384(text)
	unlikeAddresses(text)
	to := func(from, to string) func(string) string {
		return func(s string) string { return strings.Replace(s, from, to, 1) }
	}
	write := func(text string) {
		m := &lines384{home: map[string]site{"a": {"x0", 0}, "b": {"x0", 48}, "r": {"x0", 96}}}
		m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd, m.frame.out = 0, 96, 16, 2048, 96
		m.write(&file{print: printA64, names: map[string]string{"mem": "x28"}}, text, map[string]class{"r": loose}, 0, 28)
	}
	write("c, d = a*b, b*a; r ~ c - a")
	wrong := map[string]func(){
		"call":  func() { write("c, d = a*half(a), b*half(b); r ~ c - a") },
		"sum":   func() { write("c, d = a*b + half(a), b*a + half(b); r ~ c - a") },
		"waits": func() { write("c, d := a*b, b*a; r ~ c - a") },
		"woven": func() { write("| c, d = a*b, b*a; r ~ c - a") },
		"form":  func() { write("c, d = a*b, b*b; r ~ c - a") },
		"order": func() { write("c, d = a*b, b*a; e, f = d*a, c*a; r ~ e - a") },
		"pair":  func() { write("c, d = a*b, b*a; e, f = c*a, b*a; r ~ e - a") },
		"range": func() { write("c, d = a + b, b + a; r ~ c - a") },
		"early": func() { write("e = a*b; c, d = e*b, b*a; | r ~ c - a") },
		"soon":  func() { write("e = a*b; c, d = a*b, b*a; | a = b - b; r ~ c - a") },
		"loose": func() { write("c, d = a*b, b*a; r ~ a - c") },
		"dropped": func() {
			m := &lines384{plan: &plan{}, follows: map[*instr]*instr{}}
			x := listOf(&planned{}, &planned{})
			m.op("adc", m.fits("add", 2, x, x)[0], nil)
		},
		"cut":   func() { followLines(base384A64, to("#16 ", "#8 ")) },
		"carry": func() { followLines(base384A64, to("ssra", "usra")) },
		"top":   func() { settles(to(".2d, #14", ".2d, #15")) },
		"sign":  func() { settles(to("asr #63", "lsr #63")) },
		"table": func() { wholeComb384(to("table2:\n", "table2:\n\t.quad 0x0\n")(text), any) },
		"entry": func() {
			allEntries384(regexp.MustCompile("(Lcomb384_table3:\n(.*\n){99}\t.quad 0x)..").ReplaceAllString(text, "${1}5a"))
		},
		"branch": func() {
			alikeComb384(to("Lcomb384_begin:\n", "\tcbz x7, Lodd\n\tmov x0, x0\nLodd:\nLcomb384_begin:\n")(text), big.NewInt(1), big.NewInt(2))
		},
		"argued": func() {
			c := a64Comb384()
			c.sets[0].lowest, c.sets[1].lowest = 96, 0
			c.argued384()
		},
		"stack": func() {
			openFrame(&file{print: printA64}, "Lfastp384_core_base_a64h_v2_large", a64Comb384().frame()+16)
		},
		"below": func() { wholeComb384(to("Lcomb384_begin:\n", "Lcomb384_begin:\n\tstur xzr, [x0, #-8]\n")(text), any) },
		"tooth": func() { wholeComb384(to("ldur q24, [x6, #9]", "ldur q24, [x6, #10]")(text), any) },
		"turn": func() {
			wholeComb384(to("0xffffffffffffffff, 0xffffff\n", "0xffffffffffffffff, 0xffffffff\n")(text), any)
		},
		"whole": func() {
			unlikeAddresses(strings.NewReplacer("add x28, x28, #4", "add x28, x28, #0", "sub x28, x28, #4", "sub x28, x28, #0", "#2636", "#2640").Replace(text))
		},
		"columns": func() { wholeComb384(to("sub x1, x1, #384", "sub x1, x1, #768")(text), any) },
	}
	for _, text := range []string{begin384, column384, last384} { // each sign and each factor 2
		for i := range text {
			if other := map[byte]string{'+': "-", '-': "+", '2': "3"}[text[i]]; other != "" && (text[i] != '2' || text[i+1] == '*') && !strings.HasPrefix(text[i:], "- 2*H") && !strings.HasPrefix(text[i:], "2*H") {
				if text[i+1] != ' ' && text[i] == '-' {
					other = ""
				}
				wrong[fmt.Sprint(text[max(0, i-12):i+1], i)] = func() {
					combLawful(func(s string) string {
						return map[bool]string{true: text[:i] + other + text[i+1:], false: s}[s == text]
					})
				}
			}
		}
	}
	stops(t, wrong)
}
