package main

import (
	"math/big"
	"testing"
)

// workOut runs lines on numbers modulo m. It knows half; calls has the others.
func workOut(lines []formulaLine, m *big.Int, values map[string]*big.Int, calls map[string]func(*big.Int) *big.Int) {
	f := algebra[*big.Int]{
		value: func(call, name string) *big.Int {
			x := values[name]
			require(x != nil && (call == "" || call == "half" || calls[call] != nil), "no value: "+call+" "+name)
			if call == "half" {
				return new(big.Int).Mul(x, new(big.Int).ModInverse(big.NewInt(2), m))
			} else if call != "" {
				return calls[call](x)
			}
			return x
		},
		product: func(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) },
		added: func(c []int, x []*big.Int) *big.Int {
			sum := new(big.Int)
			for i := range x {
				sum.Add(sum, new(big.Int).Mul(big.NewInt(int64(c[i])), x[i]))
			}
			return sum.Mod(sum, m)
		},
	}
	for _, l := range lines {
		var made []*big.Int
		for i := range l.sums {
			made = append(made, f.of(l.terms(i)))
		}
		for i, name := range l.names {
			values[name] = made[i]
		}
	}
}

func TestFormulas(t *testing.T) {
	v := map[string]*big.Int{"a": big.NewInt(3), "b": big.NewInt(5)}
	workOut(formulas("| x = -2*a*(b - a) + half(b); soon: y := a*a\n a, b ~ b, -(a + 2*y)"), big.NewInt(101), v, nil)
	if v["x"].Int64() != 41 || v["a"].Int64() != 5 || v["b"].Int64() != 80 {
		t.Error(v)
	}
	workOut(formulas("c = a - 2*b*x # a remark\n d = -a*(b*x)"), big.NewInt(101), v, nil)
	if v["c"].Int64() != 10 || v["d"].Int64() != 63 {
		t.Error(v)
	}
	if s := withNames("νa = ηb + a", "a", "q", "b", "r"); s != "νa = ηb + q" {
		t.Error(s)
	}
	for _, text := range []string{"x", "x = ", "= a", "x, y = a", "x = a*b*c", "x = a/2", "x = f(a, b)", "x = f(a+b)", "x = 1.5*a", "x = +a", "2x = a", "|", "x = a)+(b",
		"x = a*b)(c", "x y = a", "x = a...", "x = half(a...)", "x = a,", "x = a /* + b */", "x, x = a, b", "x = (a*b)*c"} {
		func() {
			defer func() {
				if recover() == nil {
					t.Error("not refused:", text)
				}
			}()
			formulas(text)[0].reads()
		}()
	}
}

// Each writer refuses, by name, the lines that it cannot write.
func TestWritersRefuse(t *testing.T) {
	called := func(text string) func() {
		return func() { inCalls(text, func(...string) {}, func(string, bool, string, ...string) {}) }
	}
	refusesAll(t, []refusal{
		{"takes one name", func() { formulas("x = (f)(a)")[0].reads() }},
		{"takes one name", func() { formulas("x = f(2)")[0].reads() }},
		{"not a sum", func() { formulas("x = a & b")[0].reads() }},
		{"three factors", func() { formulas("x = (a*b)*c")[0].reads() }},
		{"<nil>", func() { formulas("x = (a*b + c)*d")[0].reads() }},
		{"not a whole number", func() { formulas("x = 0x1*a")[0].reads() }},
		{"no value", func() { workOut(formulas("x = a"), big.NewInt(7), nil, nil) }},
		{"is for sums", func() { p := newLines(); p.pin("a r", 0, 48); p.given("a", upToP); p.run("r ~ a*a") }},
		{"no such word", called("soon: x = a + b")},
		{"cannot write", called("x = a + half(b)")},
		{"cannot write", called("x = a + 0*b")},
		{"cannot write", called("x = half(a)*b")},
		{"cannot write", called("x = (a + b)*b")},
		{"cannot write", called("x = (2*a)*b")},
		{"no such word", func() { call384x(formulas("soon: x = a + b")[0]) }},
		{"not one call", func() { formula384x{"x y a b", "a b", "x", "y ~ x + a"}.check(2, 4) }},
		{"no such word", func() { laneRounds("soon: x = a*b") }},
		{"no such word", func() { new(listing).run("soon: x = a*b") }},
		{"cannot write", func() { new(listing).run("x = a + b") }},
		{"cannot write", func() { new(listing).run("x, y = a*b, a*a") }},
		{"no lanes", func() { newChain521(x86File()).follows("x, y = a*a, a*b") }},
		{"no such line", func() { (&program{laneField: lanes521}).lines("first: x = a*b", nil) }},
		{"no such line", func() { (&program{laneField: lanes521}).lines("| first: x ~ a", nil) }},
	})
}
