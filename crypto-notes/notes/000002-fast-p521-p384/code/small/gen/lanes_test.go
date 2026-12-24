package main

import (
	"crypto/elliptic"
	"math/big"
	"regexp"
	"slices"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// The texts of sums and products give what their steps state, within their ranges, on operands at the ends of theirs.
func checkSteps(t *testing.T, steps []*laneStep) {
	for _, s := range steps {
		if s.own != nil {
			continue
		}
		g := newGraph()
		s.graph(g)
		for range 12 {
			known, most, in := map[*value]words4{}, noise.Intn(5), make([][]words4, len(s.in))
			for i, x := range s.in {
				for _, r := range x.limbs {
					var w words4
					for l := range w {
						w[l] = []int64{r.lo, r.lo + noise.Int63n(r.hi-r.lo+1), r.hi}[2-oneIf(noise.Intn(4) >= most)*(1+noise.Intn(2))]
					}
					in[i] = append(in[i], w)
				}
			}
			out := runMemory(t, g, known, func(base, k int) words4 { return in[base][k] })
			number := func(e []words4, l int64) *big.Int {
				sum := new(big.Int)
				for i, k := range s.limb {
					sum.Add(sum, new(big.Int).Lsh(big.NewInt(e[k][l]), uint(s.at[i])))
				}
				return sum
			}
			for i := range s.out {
				want := s.value(i, func(x *waiting, l int64) *big.Int { return number(in[slices.Index(s.in, x)], l) })
				for l := range int64(4) {
					if got := number(out[i], l); got.Mod(got, s.prime).Cmp(want[l]) != 0 {
						t.Fatal("a wrong ", s.kind)
					}
				}
			}
		}
	}
}

// value is result i of a step of sums or products.
func (s *laneStep) value(i int, of func(x *waiting, l int64) *big.Int) (v [4]*big.Int) {
	for l := range int64(4) {
		in := func(j int) *big.Int { return of(s.in[j], l) }
		x, j := new(big.Int), i-oneIf(s.kind != "sums")
		switch {
		case j >= 0:
			for _, a := range s.sums[j] {
				if y := big.NewInt(a.times); a.waiting == nil && has(a.mask, int(l)) {
					x.Add(x, y)
				} else if a.waiting != nil && a.by == s {
					x.Add(x, y.Mul(y, s.value(0, of)[l]))
				} else if has(a.mask, int(l)) {
					x.Add(x, y.Mul(y, of(a.waiting, a.lanes[l])))
				}
			}
		case s.kind == "lessmul":
			x.Mul(in(0), in(1)).Sub(x, in(2))
		case s.kind[:3] == "sqr":
			if x.Mul(in(0), in(0)); len(s.in) == 2 {
				x.Sub(x, in(1))
			}
		case s.kind == "mulless":
			x.Mul(in(0), in(1)).Lsh(x, 1).Sub(x, in(2))
		default:
			for j := 0; j < len(s.in); j += 2 {
				x.Add(x, new(big.Int).Mul(in(j), in(j+1)))
			}
		}
		v[l] = x.Mod(x, s.prime)
	}
	return v
}

// runMemory is run for a graph that reads operands and stores results.
func runMemory(t *testing.T, g *graph, known map[*value]words4, operand func(base, k int) words4) (out [2][]words4) {
	out = [2][]words4{make([]words4, 11), make([]words4, 11)}
	rest := newGraph()
	for _, v := range g.values {
		for _, x := range v.in {
			for i, r := range laneOperands {
				if x.loaded() && x.address.Base == r {
					w := operand(i, x.address.Disp/32)
					if x.op == "VPBROADCASTQ" {
						w = all(w[x.address.Disp%32/8])
					}
					x.ranges = exactly(w)
				}
			}
		}
		if v.op == "store" {
			x := known[v.in[0]]
			if v.in[0].loaded() {
				x = words4{v.in[0].ranges[0].lo, v.in[0].ranges[1].lo, v.in[0].ranges[2].lo, v.in[0].ranges[3].lo}
			}
			out[oneIf(v.address.Base == laneResults[1])][v.address.Disp/32] = x
		} else if !v.loaded() {
			rest.values = []*value{v}
			run(t, rest, known)
		}
	}
	return out
}

func TestLanesRefuse(t *testing.T) {
	for _, p := range []*laneField{lanes384, lanes521} {
		wide := func() sum { return p.given(0, func(int) span { return span{0, 1 << 52} }) }
		fresh := func() sum { return p.given(0, p.product) }
		refuses(t, "", func() { (&program{laneField: p}).mul(fresh(), fresh()); panic("") })
		for _, wrong := range []func(m *program){
			func(m *program) { m.mul(wide(), fresh()) },
			func(m *program) { m.mul(fresh(), wide()) },
			func(m *program) { m.sqr(wide()) },
			func(m *program) { m.multiply("mul2", fresh(), fresh(), fresh().by(40), fresh()) },
		} {
			if holds(func() { wrong(&program{laneField: p}) }) {
				t.Error(p.name, ": a factor out of range passes")
			}
		}
	}
}

// reach agrees with trying all signs, and the checks refuse layouts that can fail.
func TestSigns(t *testing.T) {
	for range 200 {
		places, found := make([]int, 1+noise.Intn(7)), map[int64]bool{}
		for i := range places {
			places[i] = noise.Intn(5)
		}
		for bits := range 1 << len(places) {
			sum := int64(0)
			for i, at := range places {
				sum += int64(2*(bits>>i&1)-1) << at
			}
			found[sum] = true
		}
		for x := int64(-120); x <= 120; x++ {
			if reach(places, big.NewInt(x)) != found[x] {
				t.Fatal(places, x)
			}
		}
	}
	n := big.NewInt(251)
	refuses(t, "a step can fail", func() { signs{{0, 3}}.and(signs{{0, 3}}).neverZero(n) })
	refuses(t, "a step can fail", func() { signs{{0, 1, 2, 3}}.and(signs{{4, 5, 6, 7}}).neverZero(n) })
	refuses(t, "do not tile", func() { signs{{0, 4}, {0, 4}, {0, 4}, {0, 5}}.joins(1, n) })
	refuses(t, "the last addition", func() { signs{{0, 4}, {0, 4}, {0, 4}, {0, 4}}.joins(1, n) })
	signs{{0, 4}, {0, 4}, {0, 4}, {0, 4}}.joins(1, big.NewInt(223))
}

// Under a secret mask no operand comes from memory. Places, the stack, seeds and negations are checked.
func TestLanesGuards(t *testing.T) {
	blank := func() *file { f := x86File(); f.forIFMA = true; return f }
	for mask, loads := range map[int]bool{lane1: true, secret(0): false} {
		f, g := blank(), newGraph()
		x := g.arrives(0, same(0, 1))
		g.store(g.addIn(mask, x, x, g.constant(all(5))), byteAt(0, RDI))
		if g.emit(f, &maskSet{mask}); regexp.MustCompile("\\(.*\\{%k").MatchString(f.String()) != loads {
			t.Error(f.String())
		}
	}
	g := newGraph()
	refuses(t, "may be negative", func() { g.negatedIn(secret(0), g.constant(all(6)), g.arrives(0, same(0, 7))) })
	refuses(t, "a load under a secret mask", func() {
		g := newGraph()
		x := g.arrives(0, same(0, 1))
		g.store(g.op("VINSERTI64X4", 1, secret(0), x, x, g.load(byteAt(0, RSI), same(0, 1)), unknown), byteAt(0, RDI))
		g.emit(blank(), &maskSet{secret(0)})
	})
	step := &laneStep{laneField: &laneField{ifmaField: ifma521, wide: true}, own: func(_ *file, g *graph) { g.seed([4]int64{0, 1, 0, 0}) }}
	refuses(t, "the lanes differ", func() { step.text(blank()) })
	x8 := step.given(0, product521)
	step.sums, step.forms, step.local = []sum{x8.from(otherHalf[:]...)}, []int{firstFactor}, map[*waiting]element{}
	step.local[x8[0].waiting] = step.each(func(int) *value { v := g.arrives(nothing, same(0, 1)); v.upper = same(0, 2); return v })
	refuses(t, "the halves differ", func() { step.added(g, 0) })
	fresh := func() *program {
		return &program{laneField: &laneField{ifmaField: ifma384, product: lanes384.product, write: lanes384.write, masks: lanes384.masks}, slotsAt: 512}
	}
	m := fresh()
	refuses(t, "too little stack", func() { m.enter(blank(), "fastp384_none", 0) })
	refuses(t, "too little stack", func() { m.enter(blank(), "fastp384_comb", 1<<20) })
	x := m.given(0, m.product)
	y := m.sqr(x)
	y[0].place = 0
	refuses(t, "overwritten too early", func() { m.run(blank(), m.order(m.mul(x, y)[0].waiting)) })
	m = fresh()
	a, b := m.both(m.given(0, m.product).by(2), m.given(256, m.product).by(2)) // a is never read
	if m.run(blank(), m.order(m.sqr(b)[0].waiting)); a[0].place == b[0].place {
		t.Error("two results in one slot")
	}
}

// Lines that are no step are refused.
func TestLaneLinesRefuse(t *testing.T) {
	for text, why := range map[string]string{"x := a*b": "no such line", "x = 2*a*b": "no number", "x = a + a*b": "come first",
		"x = a*b + a*a + b": "not one step", "x = a*b - a": "not one step", "x = c*a": "no value", "x = half(a)": "no value",
		"x, y = a*b, a*a": "four lanes", "first: x ~ a": "no such factor", "soon: x ~ a": "no such word", "| x ~ a": "no step before", "x ~ a*b": "has no product",
		"x = a*(a*b)": "has no product", "x = a + b; | y ~ 2*a": "takes one sum", "w, x, y, z = a*a, a*b, a, b*b": "one product",
		"384 x = a*b; | y ~ x + a; | z ~ x + b": "takes one sum"} {
		m := &program{laneField: lanes521}
		if rest, is := strings.CutPrefix(text, "384 "); is {
			m.laneField, text = lanes384, rest
		}
		refuses(t, why, func() { m.lines(text, map[string]sum{"a": m.given(0, m.product), "b": m.given(0, m.product)}) })
	}
}

// The programs that choose their lanes by hand are their lines.
func TestLaneEnds(t *testing.T) {
	for _, c := range []struct {
		field   *laneField
		p       *big.Int
		text    string
		in      []string
		out     string
		program func(m *program, in []sum) *waiting
	}{
		{lanes384, p384, planeEntry384, []string{"x n z n"}, "s eta t H", func(m *program, in []sum) *waiting { return m.intoPlane(in[0])[0].waiting }},
		{wide521, elliptic.P521().Params().P, wideEnd521, []string{"zz e X w", "n _ _ _", "F _ _ _", "_ FF _ _"}, "X Y Z",
			func(m *program, in []sum) *waiting { return wideEnd(m, in[0], in[1], in[2], in[3]) }},
	} {
		m, named, value := &program{laneField: c.field}, map[string]*big.Int{}, map[*waiting][4]*big.Int{}
		var in []sum
		for _, names := range c.in {
			var lanes [4]*big.Int
			for l, name := range strings.Fields(names) {
				if named[name] == nil || name == "_" {
					named[name] = new(big.Int).Rand(noise, c.p)
				}
				lanes[l] = named[name]
			}
			in = append(in, m.given(0, m.product))
			value[in[len(in)-1][0].waiting] = lanes
		}
		result := c.program(m, in)
		for _, s := range m.order(result) {
			for i, out := range s.out {
				value[out] = s.value(i, func(x *waiting, l int64) *big.Int { return value[x][l] })
			}
		}
		workOut(formulas(c.text), c.p, named, nil)
		for l, name := range strings.Fields(c.out) {
			if new(big.Int).Mod(value[result][l], c.p).Cmp(named[name]) != 0 {
				t.Error(name)
			}
		}
	}
}
