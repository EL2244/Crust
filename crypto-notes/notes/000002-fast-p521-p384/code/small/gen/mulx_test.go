package main

import (
	"crypto/elliptic"
	"fmt"
	"maps"
	"math/big"
	"math/rand"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A wrong table or constant of the fields mulx stops the generator, for that reason.
func TestMulxRefuses(t *testing.T) {
	write := func() {
		f := x86File()
		mulx521(f)
		f.flush()
	}
	gather := func(k int, list string) func() {
		return func() {
			defer func(old string) { gathers[k] = old }(gathers[k])
			gathers[k] = list
			write()
		}
	}
	// gathered runs check with more shares for small product k.
	gathered := func(k int, more string, check func()) func() {
		return func() {
			defer func(old string) { gathers[k] = old }(gathers[k])
			gathers[k] += more
			check()
		}
	}
	const largest = 0x6dd1ef1d22ad7e8 // limb that checkProduct521x takes
	product := func(limb int64) func() { return func() { checkProduct521x(limb) } }
	loops := func(m *formula384x) func() {
		return func() {
			defer func(old formula384x) { *m = old }(*m)
			m.state = strings.Join(strings.Fields(m.state)[1:], " ")
			loops384x(x86File())
		}
	}
	slotOf := func(size int, unit func(*file)) func() {
		return func() {
			defer func(old int) { slot = old }(slot)
			slot = size
			unit(x86File())
		}
	}
	lane := func(x []uint64, l int, value uint64) func() {
		return func() {
			defer func(old uint64) { x[l] = old }(x[l])
			x[l] = value
			write()
		}
	}
	x0, x1, x2, xx1, xx2 := right(0, 0), right(0, 1), right(0, 2), double(0, 1), double(0, 2)
	terms := func(last ...term521) func() {
		return func() {
			checkTerms521(0, append([]term521{{0, xx2, xx1}, {1, xx2, x2}, {2, xx2, x0}, {0, x0, x0}, {1, x0, xx1}}, last...))
		}
	}
	formula := func(places, lines string) func() {
		return func() { formula384x{places, "a b", "x", lines}.check(2, 4) }
	}
	call := func(line string) func() { return func() { call384x(formulas(line)[0]) } }
	rounds := func(list ...round) string {
		f := x86File()
		rounds521x(f, list, stepRoom, nil, map[string]input521x{"x": {scratch(0), 0}})
		return f.String()
	}
	sum := func(plus, minus int) func() {
		return func() {
			sum521x(x86File(), "a"+strings.Repeat("+a", plus-1)+strings.Repeat("-a", minus), func(string, int) Mem { return at(0, RSI) })
		}
	}
	// The ninth sum takes the place of the first, which has to be added up again.
	text := rounds(round{"a b c d", "x x x x", "x x x x"}, round{"e f g h", "a+b a+c b+c a+a", "b+b c+c a-b a-c"},
		round{"i j k l", "b-c a+b x x", "x x x x"})
	if strings.Count(text, "call Lcarry521x") != 10 {
		t.Error("sums")
	}
	// So has a sum of which a term was written again.
	text = rounds(round{"e f g h", "a+b x x x", "x x x x"}, round{"a b c d", "x x x x", "x x x x"}, round{"i j k l", "a+b x x x", "x x x x"})
	if strings.Count(text, "call Lcarry521x") != 2 {
		t.Error("a stale sum")
	}
	for _, c := range []struct {
		why   string
		wrong func()
	}{
		{"not the product", gather(1, "u0+low u0+high")},
		{"not the product", gather(3, "c0+low c1-low c2+low c1+high c2-high u0-high")},
		{"not the product", gather(5, "u0-low u1+low c2-low u2+high u0-high")},
		{"the bias", gather(5, gathers[5]+strings.Repeat(" u0-low u0+low", 3))},
		// Lane 0 of the first third has most: 18 high parts of products of limbs, 3 low words and the bias.
		{"<nil>", gathered(5, strings.Repeat(" c0+high c0-high", 20), product(largest))},
		{"the sum", gathered(5, strings.Repeat(" c0+high c0-high", 21), product(largest))},
		{"the sum", product(largest + 1)},
		{"<nil>", gathered(5, strings.Repeat(" u1-low u1+low", 2), product(most521x))},
		{"the bias", gathered(5, strings.Repeat(" u1-low u1+low", 3), product(most521x))},
		{"not the product", gathered(5, " u2+low", product(most521x))},
		{"not the product", gathered(5, " u2+high", product(most521x))},
		{"the bias", func() { defer func() { upShifts[2] = 0 }(); upShifts[2] = 2; checkProduct521x(most521x) }},
		{"the start of a sum", gathered(0, " u1-high", func() { gather521(x86File(), 0) })},
		{"the start of a sum", gathered(0, " u1+low", func() { gather521(x86File(), 0) })},
		{"<nil>", gathered(0, " c2-low", func() { gather521(x86File(), 0) })},
		{"not the terms", func() { columns521(x86File(), 0, []term521{{0, x0, x0}}) }},
		{"places of the state", loops(&twice384x)},
		{"places of the state", loops(&step384x)},
		{"the size of a slot", slotOf(72, wmul)},
		{"the scratch of wmul", slotOf(88, wmul)},
		{"the start of a sum", gather(5, "u0-low u1+low c2-low u2+high u0-high u1-high u2+low u2-low")},
		{"the start of a sum", gather(0, "c2+low c1+high c1-high u0+high")},
		{"u0*low", gather(1, "u0*low u1+high")},
		{"thirdUp", lane(upShifts, 0, 0)},
		{"thirdUp", func() { defer func() { upOrder = 0xd2 }(); upOrder = 0xc9; write() }},
		{"carries", lane(masks521x, 0, mask58+4)},
		{"limbs of the bias", lane(bias0, 0, leastBias-8)},
		{"a multiple of p", lane(bias0, 0, mostBias)},
		{"a multiple of p", lane(bias0, 1, leastBias)},
		{"<nil>", terms(term521{2, x1, x1})},
		{"not the terms", terms()},
		{"not the terms", terms(term521{1, x1, x1})},
		{"not the terms", terms(term521{2, x1, xx1})},
		{"another product", terms(term521{2, x1, right(1, 1)})},
		{"another product", terms(term521{2, left(0, 1), x1})},
		{"factors", terms(term521{2, x1, factor521{x1.at, 0, 1, 4}})},
		{"factors", terms(term521{2, factor521{x1.at, 0, 1, 4}, x1})},
		{"columns", terms(term521{0, xx1, xx1}, term521{0, xx1, xx1}, term521{0, xx1, xx1})},
		{"elements behind d", func() { rounds521x(x86File(), twiceRounds, 15, nil, nil) }},
		{"after its round wrote it", func() { rounds(round{"a b c d", "a a b c", "a a b c"}) }},
		{"before it is stored", func() { rounds(round{"_ _ _ d", "_ _ _ x", "_ _ _ x"}) }},
		{"every product reads", func() { rounds(round{"_ _ _ d", "_ _ _ d", "_ _ _ d"}) }},
		{"takes the place of the first", func() {
			rounds(round{"a b c d", "x x x x", "x x x x"}, round{"e f g h", "a+b a+c b+c a+a", "b+b c+c a-b a-c"},
				round{"i j k l", "a+b x x x", "b-c x x x"})
		}},
		{"a turn ends", func() { rounds(round{"a b _ _", "x x _ _", "x x _ _"}, round{"c _ _ d", "b _ _ x", "b _ _ x"}) }},
		{"<nil>", sum(55, 7)},
		{"the bias", sum(1, 8)},
		{"the sum", sum(56, 0)},
		{"-a", func() { summands("-a") }},
		{"z has no place", func() { loop384x(x86File(), formula384x{places: "a", lines: "a = a + z"}, func() {}) }},
		{"not a byte", func() { defer func() { upOrder = 0xd2 }(); upOrder = 0x1d2; checkConstants521x() }},
		{"<nil>", gathered(5, strings.Repeat(" c2-low c2+low", 5), product(most521x))},
		{"the bias", gathered(5, strings.Repeat(" c2-low c2+low", 6), product(most521x))},
		{"<nil>", gathered(5, strings.Repeat(" u2-low u2+low", 2), product(most521x))},
		{"the bias", gathered(5, strings.Repeat(" u2-low u2+low", 3), product(most521x))},
		{"<nil>", formula("x y a b", "y = x * a\na = y - b")},
		{"places of the state", formula("x a b y", "a = a + b")},
		{"places of the state", formula("x y b a", "a = a + b")},
		{"no formula", formula("x y a b", "a = a / b")},
		{"begins with a plus", func() { laneRounds("a = (-a + b)*b") }},
		{"one product", func() { laneRounds("a, _ = a*a, 2*_") }},
		{"not one call", call("a = 2*a*b")},
		{"not one call", call("a = a*(2*b)")},
		{"not one call", call("a = a + 2*b")},
		{"not one call", call("a = -a + b")},
		{"not one call", call("a = a + half(b)")},
		{"not one call", call("a = half(a)*b")},
		{"not one call", call("a ~ a + b")},
		{"not one call", call("a = a + b + b")},
		{"one product", func() { laneRounds("a, b = a*a, b") }},
		{"one product", func() { laneRounds("a, b = a*a, b*b + a") }},
		{"one product", func() { laneRounds("a, b := a*a, b*b") }},
		{"sum of names", func() { laneRounds("a, b = a*a, b*(a*a + b)") }},
		{"sum of names", func() { laneRounds("a, b = a*a, b*half(a)") }},
		{"before it is written", formula("x y a b", "a = y + b")},
		{"used twice", func() { row384(x86File(), []GPPhysical{R8, R9, R10, R11, R12, R13, R8}, 0, 0, true) }},
		{"used twice", func() { row384(x86File(), []GPPhysical{R8, R9, R10, R11, R12, R13, RSI}, 0, 0, true) }},
		{"scratch", func() { viaR8((fieldAt - scratchAt) / 8) }},
		{"scratch", func() { moveSlot(x86File(), RSI, (fieldAt-scratchAt)/8-9, R8) }},
		{"<nil>", func() { moveSlot(x86File(), RSI, (fieldAt-scratchAt)/8-10, R8) }},
	} {
		refuses(t, c.why, c.wrong)
	}
}

// The formulas of mulx384.go leave the state that the rounds leave, on random numbers.
func TestFormulas384x(t *testing.T) {
	p := elliptic.P384().Params().P
	for _, c := range []struct {
		formula       formula384x
		rounds, state string // the state from the names of the rounds
	}{{twice384x, twiceLines, "s, eta, t, H = s, eta, t, H"}, {step384x, stepLines, "z, e, X, w, b = z, e, a + D, w, b"}} {
		there := map[string]*big.Int{}
		for i, name := range strings.Fields("_ s eta t H z e a D w b x n m v") {
			there[name] = new(big.Int).Rand(rand.New(rand.NewSource(int64(i))), p)
		}
		here, calls, spelled := maps.Clone(there), c.state, "" // as the writers take the lines
		for _, l := range formulas(c.formula.lines) {
			unit, a, b := call384x(l)
			calls += fmt.Sprint(";", l.names[0], " = ", a, map[string]string{"plus384x": "+", "minus384x": "-", "product384x": "*", "square384x": "*"}[unit], b)
		}
		for _, r := range laneRounds(c.rounds) {
			a, b := strings.Fields(r.a), strings.Fields(r.b)
			for lane := range a {
				a[lane] = "(" + a[lane] + ")*(" + b[lane] + ")"
			}
			spelled += strings.ReplaceAll(r.out, " ", ",") + " = " + strings.Join(a, ",") + ";"
		}
		workOut(formulas(calls), p, here, nil)
		workOut(formulas(spelled+c.state), p, there, nil)
		for _, name := range strings.Fields(c.formula.state) {
			if here[name].Cmp(there[name]) != 0 {
				t.Error(name)
			}
		}
	}
}
