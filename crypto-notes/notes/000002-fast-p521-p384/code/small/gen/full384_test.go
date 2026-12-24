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

type residues384 map[string]*big.Int

// run works the lines out modulo p. An element with H is taken for what it stands for.
func (s residues384) run(text string) residues384 {
	same := func(x *big.Int) *big.Int { return x }
	workOut(formulas(text), prime384, s, map[string]func(*big.Int) *big.Int{"tight": same, "unh": same, "raise": same})
	return s
}

func rangeOf(kind class) extent {
	return []extent{{new(big.Int), prime384}, below(384), below(768), {lift384, sumOf(prime384, lift384)}}[kind]
}

// veil does to word i of a wide value in memory what settle does.
func (m *runner) veil(at int64, i int) {
	for k := at + 88; i == 11 && k < at+96; k++ {
		p := m.memory[k]
		p.flip ^= 0x55
		m.memory[k] = p
	}
}

func (m *runner) number(at int64, kind class) *form {
	x := zero
	for i := range 6 + 6*oneIf(kind == wide) {
		m.veil(at, i)
		x = x.add(m.read(at+int64(8*i), 8).bits(0, 64).shl(64 * i))
		m.veil(at, i)
	}
	return x
}

func (m *runner) put(at int64, kind class, x *form) {
	for i := range 6 + 6*oneIf(kind == wide) {
		m.write(at+int64(8*i), x.bits(64*i, 64*i+64), 8)
		m.veil(at, i)
	}
}

// anyWords are unknowns of their own, which forms follow through products. They cover all values of a factor.
func anyWords(n int) (w []*form, sum *form) {
	sum = zero
	for i := range n {
		w = append(w, anyIn(below(64)))
		sum = sum.add(w[i].shl(64 * i))
	}
	return w, sum
}

func meant(x *form, kind class) *big.Int {
	return x.sub(large(timesOf(lift384, big.NewInt(int64(oneIf(kind == withH)))))).sample(prime384)
}

// corrected follows the chain that adds or subtracts δ or p under a mask. The six words and the carry before it make a
// value, whose range shows that the chain ends in the range of the result. That result is a new unknown. That the value
// of a reduction is at least −p is argued at reduce.
func (m *runner) corrected(mask int64, loosely, argued bool) (wasTight bool) {
	condition, carry := m.lines[m.pc][4], m.carry
	m.set(m.lines[m.pc][1], octets(small(mask), 8))
	m.pc++
	sets := func() bool { return slices.Contains(strings.Fields("adds adcs adc subs sbcs sbc"), m.lines[m.pc][0]) }
	var result, value, under *form
	var plus, negate bool
	var unknown int
	var factor []*form
	for i := range 6 {
		for ; !sets(); m.pc++ {
			m.step(m.lines[m.pc][0], m.lines[m.pc][1:])
		}
		o := m.lines[m.pc]
		if i == 0 {
			plus, negate = o[0] == "adds", o[0] == "subs" && condition == "cc"
			result, value, under = anyIn(rangeOf(class(oneIf(plus || loosely && !negate)))), carry.sub(small(int64(oneIf(!plus)))).shl(384), zero
			if unknown = len(samples) - 1; slices.ContainsFunc(m.lines[m.pc:], func(o []string) bool { return o[0] == "mul" }) {
				factor, _ = anyWords(6)
			}
		}
		names := map[bool]string{true: "adds adcs adcs adcs adcs adc", false: "subs sbcs sbcs sbcs sbcs sbc"}[plus]
		require(o[0] == strings.Fields(names)[i] && plus != (condition == "cs" || negate), "not a correction")
		value, under = value.add(m.get(o[2+oneIf(negate)]).bits(0, 64).shl(64*i)), under.add(m.get(o[3-oneIf(negate)]).bits(0, 64).shl(64*i))
		if m.set(o[1], octets(result.bits(64*i, 64*i+64), 8)); factor != nil {
			m.set(o[1], octets(factor[i], 8))
		}
		m.pc++
	}
	constant := timesOf(map[bool]*big.Int{true: prime384, false: over384}[negate], big.NewInt(-mask))
	under.within(extent{constant, constant})
	if plus {
		value.within(extent{new(big.Int), sumOf(ones(384), prime384)})
	} else if least := new(big.Int).Neg(prime384); argued {
		extent{least, value.hi}.within(extent{least, result.hi})
	} else {
		value.within(extent{least, result.hi})
	}
	if m.carry, samples[unknown] = nil, value.sample(prime384); negate {
		samples[unknown].Neg(samples[unknown])
	}
	for i := range factor {
		samples[unknown+1+i] = []*big.Int{new(big.Int), samples[unknown]}[oneIf(i == 0)]
	}
	return value.hi.Cmp(prime384) <= 0
}

var added = regexp.MustCompile(`(\(|[+-] (2\*)?)#( |\)|$)`) // and not only multiplied

// alone writes a line by itself, from x0 to x1.
func alone(r record384) (m *lines384, write func() string) {
	f, kinds := &file{print: printA64, names: map[string]string{"mem": "sp"}}, map[string]class{"out": r.kind}
	m = &lines384{home: map[string]site{"out": {"x1", 0}}}
	m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd = 0, 96, 96, 608
	for i, name := range r.names {
		m.home[name], kinds[name] = site{"x0", 96 * i}, r.kinds[i]
	}
	return m, func() string { m.write(f, "out"+r.Line[strings.Index(r.Line, " "):], kinds, 0, 1); return f.String() }
}

// followLine writes one line alone and follows its text: on numbers, or on all values of the classes given. Then it
// stops before the reduction, which is followed once, on all sums.
func followLine(r record384, change func(string) string, numbers func(kind class) *big.Int) {
	part := strings.SplitN(r.Line, " ", 3)
	m, write := alone(r)
	open, sign := false, int64(1)
	if numbers == nil && r.Piece != "reduce" { // the sum, top and extra are stored as they are
		m.last = func(w []fullWord, top, extra fullWord, negate bool) []fullWord {
			open, sign = true, int64(1-2*oneIf(negate))
			return append(w, m.op("add", top, nil), extra)
		}
	} else if numbers == nil { // top is the unknown t, and extra is more by e
		m.last = func(w []fullWord, _, _ fullWord, negate bool) []fullWord {
			top := m.words("t")(0)
			return m.reduce(w, top, m.op("add", top, m.words("e")(0)), negate)
		}
	}
	text := change(write() + "\tret\n")
	var loosely []bool
	for _, mask := range []int64{0, 0, -1}[2*oneIf(numbers != nil):] {
		run, in := newRunner(text), residues384{}
		run.writes = func(int64) bool { return true }
		for i, r := range []string{"x0", "x1", "sp"} {
			run.set(r, octets(small(int64(i)<<12), 8))
		}
		for i, name := range r.names {
			x := anyIn(rangeOf(r.kinds[i]))
			if numbers != nil {
				x = large(numbers(r.kinds[i]))
			}
			run.put(int64(96*i), r.kinds[i], x)
			if k := r.kinds[i]; numbers == nil && (k == loose || k == wide || strings.Contains(part[2], "*") && !added.MatchString(strings.ReplaceAll(part[2], name, "#"))) {
				var w []*form
				w, x = anyWords(6 + 6*oneIf(k == wide))
				for j := range w {
					run.write(int64(96*i+8*j), w[j], 8)
					run.veil(int64(96*i), j)
				}
			}
			in[name] = meant(x, r.kinds[i])
		}
		if r.Piece == "reduce" {
			t, e := anyIn(between(0, 7)), small(int64(integer(r.Writes)))
			run.write(96, t, 8)
			run.write(192, e, 8)
			in["W"] = t.shl(768).add(e.sub(small(1)).shl(384)).add(run.number(0, wide)).sample(prime384)
		}
		for n := 0; run.lines[run.pc][0] != "ret"; {
			if run.lines[run.pc][0] != "csinv" || numbers != nil {
				run.pc++
				o := run.lines[run.pc-1]
				if run.step(o[0], o[1:]); r.Piece == "reduce" && o[0] == "adc" && o[2] == "xzr" { // the second fold takes any carry
					was := run.get(o[1])
					run.set(o[1], octets(anyIn(was.extent), 8))
					samples[len(samples)-1] = was.sample(prime384)
				}
				continue
			} else if n == len(loosely) {
				loosely = append(loosely, true)
			}
			loosely[n] = !run.corrected(mask, loosely[n], r.Piece == "reduce")
			n++
		}
		out := run.number(1<<12, []class{r.kind, wide}[oneIf(open)])
		if open {
			top, extra := run.read(1<<12+96, 8), run.read(1<<12+104, 8)
			top.within(between(0, 7))
			extra.sub(top).within(between(0, 4))
			out = out.add(top.shl(768)).add(extra.sub(top).sub(small(1)).shl(384)).mul(small(sign))
		} else if len(loosely) == 0 || mask != 0 {
			out.within(rangeOf(r.kind))
		}
		require(meant(out, r.kind).Cmp(in.run("out = " + part[2])["out"]) == 0, "another result")
	}
}

// followLines takes each line as the routine has it. Halves and tight sums select on a comparison, which forms do not
// follow; they are followed on numbers alone, at the ends of the ranges and between.
func followLines(routine func(*file), change func(string) string) {
	records384 = nil
	routine(&file{print: printA64})
	for n := range 10 {
		followLine(record384{Piece: "reduce", Line: []string{"r = W", "r = -W"}[n%2], Writes: fmt.Sprint(n / 2), names: []string{"W", "t", "e"}, kinds: []class{wide, loose, loose}}, change, nil)
	}
	seen := map[string]bool{}
	for _, r := range slices.Clone(records384) {
		if key := fmt.Sprint(r.Line[strings.Index(r.Line, " "):], r.kinds); !seen[key] {
			if seen[key] = true; r.pairs != nil {
				followLanes(r, change)
				continue
			}
			if !strings.Contains(r.Line, "half") && !strings.Contains(r.Line, "tight") && (strings.ContainsAny(r.Line, "*~") || !strings.Contains(r.Line, "+") || slices.Contains(r.kinds, wide)) {
				followLine(r, change, nil)
			}
			for n := range 40 {
				followLine(r, change, func(kind class) *big.Int { return edgy(kind, n) })
			}
		}
	}
}

// edgy gives the ends of the range, and from n = 2 on numbers at the ends or between.
func edgy(kind class, n int) *big.Int {
	e, step := rangeOf(kind), big.NewInt(random.Int63n(2))
	if n < 2 {
		return []*big.Int{e.lo, e.hi}[n]
	}
	between := new(big.Int).Rand(random, new(big.Int).Sub(e.hi, e.lo))
	return []*big.Int{sumOf(e.lo, step), step.Sub(e.hi, step), between.Add(between, e.lo)}[min(random.Intn(5), 2)]
}

// followPieces runs the woven text of each piece on numbers.
func followPieces(text string, records []record384) {
	for from, to := 0, 0; from < len(records); from = to {
		for to = from; to < len(records) && records[to].Piece == records[from].Piece; to++ {
		}
		for n := range 60 {
			m, s, last := newRunner(text), residues384{}, map[string]record384{}
			m.writes = func(int64) bool { return true }
			address := func(at site) int64 {
				if at.base == "" {
					return 1<<20 + int64(at.at)
				}
				return fixedValue(m.get(at.base)) + int64(at.at)
			}
			for i, r := range append(xs(0, 6), "sp") {
				m.set(r, octets(small(int64(i)<<16), 8))
			}
			m.write(address(site{"sp", rowAt384}), small(1<<20), 8)
			for _, r := range records[from:to] {
				for i, name := range r.names {
					if s[name] == nil {
						x := large(edgy(r.kinds[i], n))
						m.put(address(r.from[i]), r.kinds[i], x)
						s[name] = meant(x, r.kinds[i])
					}
				}
				s.run(r.Line)
				last[strings.Fields(r.Line)[0]] = r
			}
			results := map[string]int64{}
			for name, r := range last {
				results[name] = address(r.to)
			}
			m.pc = m.label("Ltimes384_" + records[from].Piece)
			m.run("Ltimes384_" + records[from].Piece + "_end")
			for name, r := range last {
				if r.kept {
					x := m.number(results[name], r.kind)
					x.within(rangeOf(r.kind))
					require(meant(x, r.kind).Cmp(s[name]) == 0, "another result")
				}
			}
		}
	}
}

func TestLines384(t *testing.T) { followLines(times384A64, func(s string) string { return s }) }

// lawful checks the formulas against the law of the curve.
func lawful(change func(string) string) {
	c, any := elliptic.P384(), func() *big.Int { return new(big.Int).Rand(random, prime384) }
	times := func(k int64) residues384 {
		x, y := c.ScalarBaseMult(new(big.Int).Mod(big.NewInt(k), c.Params().N).Bytes())
		return residues384{"a": x, "b": y}
	}
	// over gives k·G as (x, n = 2y) over the denominator d.
	over := func(k int64, d *big.Int) (x, n *big.Int) {
		s := times(k)
		s["d"] = d
		return s.run("d2 = d*d; d3 = d*d2; x = a*d2; n = 2*b*d3")["x"], s["n"]
	}
	state := func(k int64) residues384 {
		s := residues384{"F": any(), "Z": any(), "K": any()}.run("d = F*Z")
		s["X"], s["N"] = over(k, s["d"])
		return s.run("d2 = d*d; L = 3*(X*X - d2*d2); E = L - K*N")
	}
	is := func(k int64, d, x, n *big.Int) {
		a, b := over(k, d)
		require(a.Cmp(x) == 0 && b.Cmp(n) == 0, "another point")
	}
	stands := func(k int64, s residues384, frame, numerator string) {
		s.run("d = " + frame + "; d = d*Z; d2 = d*d; want = 3*(X*X - d2*d2); got = " + numerator)
		is(k, s["d"], s["X"], s["N"])
		require(s["want"].Cmp(s["got"]) == 0, "another tangent")
	}
	stands(-14, state(7).run(change(front384+";"+behind384)), "F", "L*N + E")
	s := state(7)
	s["x"], s["v"] = over(5, s["F"])
	stands(9, s.run(change(front384+add384)), "F", "K*N + E")
	s = residues384{"F": any(), "Z": big.NewInt(1)}
	s["x"], s["v"] = over(5, s["F"])
	stands(5, s.run(change(start384)), "F", "E")
	s = state(7).run(change(end384)).run("y = 2*y")
	is(7, s["z"], s["x"], s["y"])
	s = residues384{"z": any(), "Z": big.NewInt(1)}
	s["x"], s["y"] = over(5, s["z"])
	stands(5, s.run("y = half(y)").run(change(first384)), "z", "L")
	stands(-10, s.run(change(keep384)), "z", "L")
	is(5, s["d"], s["x"], s["n"])
	s.run(change(triple384))["Z"] = big.NewInt(1)
	stands(15, s, "F*z", "L")
	is(5, s["d"], s["x"], s["n"])
	s = residues384{"d": any(), "l": any()} // 12G and 5G over d, whose other differences multiply to l
	s["c"], s["w"] = over(12, s["d"])
	s["x"], s["n"] = over(5, s["d"])
	s.run("F = d; a = c - x; b = l").run(change(powers384)).run(change(scale384)).run("t = -c*u").run(change(both384))
	is(17, s["F"], s["xp"], s["np"])
	is(7, s["F"], s["xm"], s["nm"])
	s = residues384{"d": any(), "l": any()}
	s["x"], s["n"] = over(5, s["d"])
	is(5, s.run(change(rescale384)).run("d = d*l")["d"], s["x"], s["n"])
}

func TestFormulas384(t *testing.T) { lawful(func(s string) string { return s }) }

// The Z of P in whole384, and bits 32 to 55 of the words that it stores.
var scale384Of, upper384 = big.NewInt(3), (*[]int64)(nil)

// whole384 runs the text of the routine, and looks at the table on the way. Without k it ends there.
func whole384(text string, k *big.Int) (trace []int64) {
	table := k == nil
	if table {
		k = big.NewInt(1)
	}
	c, m := elliptic.P384(), newRunner(text)
	s := residues384{"x": c.Params().Gx, "y": c.Params().Gy, "z": scale384Of}.run("z2 = z*z; x = x*z2; y = y*(z*z2)")
	end := 1<<16 - int64(stackOf("Lfastp384_core_mul_a64_v2"))
	m.writes = func(at int64) bool { return 0 <= at && at < 144 || end <= at && at < 1<<16 }
	for _, r := range slices.Concat(xs(0, 30), keptVectors) {
		m.set(r, octets(zero, 8))
	}
	for r, at := range map[string]int64{"x0": 0, "x1": 144, "x2": 192, "sp": 1 << 16} {
		m.set(r, octets(small(at), 8))
	}
	for i, x := range []*big.Int{k, s["x"], s["y"], s["z"]} {
		m.put(int64(144+48*i), tight, large(x))
	}
	m.stored = func(at int64, n int) {
		for w := at; upper384 != nil && w < at+int64(n); w += 8 {
			*upper384 = append(*upper384, m.read(w+4, 3).bits(0, 24).lo.Int64())
		}
	}
	m.pc = m.label("Lfastp384_core_mul_a64_v2")
	m.run("Ltimes384_raised")
	for i, sp := 0, fixedValue(m.get("sp")); i < 32; i++ {
		e, at := residues384{"F": m.number(sp+fixedAt384, tight).lo}, sp+tableAt384+96*int64(i)
		e["a"], e["b"] = c.ScalarBaseMult([]byte{byte(2*i + 1)})
		e.run("F2 = F*F; x = a*F2; n = 2*b*(F*F2)")
		require(e["F"].Sign() != 0 && meant(m.number(at, tight), tight).Cmp(e["x"]) == 0 && meant(m.number(at+48, withH), withH).Cmp(e["n"]) == 0, "another entry")
	}
	if table {
		return nil
	}
	m.run("Ltimes384_end")
	s["a"], s["b"] = c.ScalarBaseMult(k.Bytes())
	s["Z"] = m.number(96, tight).lo
	s.run("Z2 = Z*Z; x = a*Z2; y = b*(Z*Z2)")
	require(s["Z"].Sign() != 0 && meant(m.number(0, tight), tight).Cmp(s["x"]) == 0 && meant(m.number(48, tight), tight).Cmp(s["y"]) == 0, "another point")
	return m.trace
}

func TestTimes384(t *testing.T) {
	f, n := &file{print: printA64}, elliptic.P384().Params().N
	records384 = nil
	times384A64(f)
	text, records := f.String(), slices.Clone(records384)
	followPieces(text, records)
	scalars := []*big.Int{big.NewInt(1), sumOf(n, big.NewInt(-102)), new(big.Int).Rand(random, n), big.NewInt(102), sumOf(n, big.NewInt(-1)), big.NewInt(2)}
	alike := func(text string, scalars ...*big.Int) {
		first := whole384(text, scalars[0])
		for _, k := range scalars[1:] {
			require(slices.Equal(first, whole384(text, k)), "another trace")
		}
	}
	alike(text, scalars...)
	to := func(from, to string) func(string) string {
		return func(s string) string { return strings.Replace(s, from, to, 1) }
	}
	after := func(label, from, other string) string {
		before, rest, _ := strings.Cut(text, label)
		return before + label + to(from, other)(rest)
	}
	write := func(text string, kinds map[string]class) {
		m := &lines384{home: map[string]site{"a": {"x0", 0}, "b": {"x0", 48}, "r": {"x0", 96}}}
		m.frame.spare, m.frame.spareEnd, m.frame.spills, m.frame.spillsEnd = 0, 96, 96, 608
		m.write(&file{print: printA64, names: map[string]string{"mem": "sp"}}, text, kinds, 0)
	}
	for _, wrong := range []struct {
		why string
		run func()
	}{
		{"another point", func() { lawful(to("A + 2*V", "A + V")) }},
		{"another tangent", func() { lawful(to("S*(S - J)", "S*(S + J)")) }},
		{"another point", func() { lawful(to("(x - xm) + n", "(x - xm) - n")) }},
		{"another result", func() { followLines(times384A64, to("adcs", "adds")) }},
		{"another result", func() { followLines(times384A64, to("adc ", "add ")) }},
		{"another result", func() { followLines(times384A64, to(", #0x1 ", ", #0x0 ")) }},
		{"is not within", func() { followLines(times384A64, to("xzr, cs", "xzr, cc")) }},
		{"another result", func() { followPieces(after("Ltimes384_add:", "sbcs", "subs x0, x0, x0\n\tsbcs"), records) }},
		{"cannot write", func() { write("c = a*b; | r = c*a", nil) }},
		{"cannot be added", func() { write("c ~ a + b; r = a*b - c", nil) }},
		{"no second operand", func() { write("c ~ a + b; r ~ a - c", nil) }},
		{"is not left", func() { write("r ~ a + b", nil) }},
		{"not a factor", func() { write("c := a*b; r = a*c", nil) }},
		{"not an element", func() { write("r = a*(b*a)", nil) }},
		{"stands alone", func() { write("r = a*b + half(a)", nil) }},
		{"stands alone", func() { write("r = -half(a)", nil) }},
		{"stands alone", func() { write("c ~ half(a); r = c*b", nil) }},
		{"are reduced", func() { write("c ~ a*b; r = c*b", nil) }},
		{"nothing waits", func() { write("c := a + b; r = c*b", nil) }},
		{"no value", func() { write("r = a*b + z", nil) }},
		{"no such call", func() { write("r = third(a)", nil) }},
		{"no such word", func() { write("between: r = a*b", nil) }},
		{"not a sign", func() { write("r = +a*b", nil) }},
		{"carry is lost", func() {
			m := &lines384{plan: &plan{}, follows: map[*instr]*instr{}}
			m.op("adds", nil, nil)
			m.op("adc", nil, nil)
			m.list = m.list[1:]
			m.carries()
		}},
		{"a multiple of a product", func() { write("r = 3*a*b", nil) }},
		{"overlap", func() { calls384(&file{print: printA64}, 2, "scale", walk{2000, 96}, walk{2192, -48}) }},
		{"less stack", func() { openFrame(&file{print: printA64}, "Lfastp384_core_mul_a64_v2", frame384+16) }},
		{"another trace", func() { // a branch on flip, and then an address from it
			alike(after("Ltimes384_rows:", "\n", "\n\tcbz x7, Lodd\n\tmov x1, x1\nLodd:\n"), scalars[0], big.NewInt(2))
		}},
		{"another trace", func() {
			alike(after("Ltimes384_rows:", "\n", "\n\tand x1, x7, #8\n\tadd x1, sp, x1\n\tldr x1, [x1, #1168]\n"), scalars[0], big.NewInt(2))
		}},
		{"may not write", func() { whole384(after("Lfastp384_core_mul_a64_v2:", "\n", "\n\tstur xzr, [x0, #-8]\n"), nil) }},
		{"another entry", func() { whole384(after("Ltimes384_both4:", "x3, #48", "x3, #96"), nil) }},
		{"another point", func() { whole384(to("mov x1, #204", "mov x1, #0")(text), scalars[1]) }},
		{"another point", func() { whole384(to("v20.b[14]", "v20.b[13]")(text), scalars[2]) }},
		{"another point", func() { whole384(to("ldr q0, [x0, #1536]", "ldr q0, [x0, #1632]")(text), big.NewInt(33+64)) }},
	} {
		func() {
			defer func() {
				if e := fmt.Sprint(recover()); !strings.Contains(e, wrong.why) {
					t.Error("not refused for ", wrong.why, ": ", e)
				}
			}()
			wrong.run()
		}()
	}
}
