package main

import (
	"fmt"
	"log"
	"math/big"
	"math/bits"
	"math/rand/v2"
	"os"
	"strings"
	"testing"
)

// halt makes log.Fatal and log.Panic end in a panic with their text.
type halt struct{}

func (halt) Write(text []byte) (int, error) { panic(string(text)) }

func TestMain(m *testing.M) {
	load()
	log.SetOutput(halt{})
	os.Exit(m.Run())
}

// stops returns why f stops the generator, or "<nil>".
func stops(f func()) (why string) {
	defer func() { why, width = fmt.Sprint(recover()), 4 }()
	f()
	return
}

type quad [4]int64

// run computes v from its operands. The masks of a sum have all lanes if on is set, and else none.
func run(v *value, in []quad, on bool) (r quad) {
	if v.op == vpxorq {
		return r
	}
	a, b := in[max(len(in)-2, 0)], in[len(in)-1]
	for l := range r {
		x, y := a[l], b[l]
		high, low := bits.Mul64(uint64(x)&(1<<52-1), uint64(y)&(1<<52-1))
		switch v.op {
		case vpaddq:
			r[l] = x + y
		case vpsubq:
			r[l] = x - y
		case vpandq:
			r[l] = x & y
		case vpternlogq:
			r[l] = in[0][l]&x | y
		case vpblendmq:
			r[l] = y
		case vpmadd52luq:
			r[l] = in[0][l] + int64(low&(1<<52-1))
		case vpmadd52huq:
			r[l] = in[0][l] + int64(high<<12|low>>52)
		case vpsllq:
			r[l] = y << v.imm
		case vpsrlq:
			r[l] = int64(uint64(y) >> v.imm)
		case vpsraq:
			r[l] = y >> v.imm
		case vpsllvq:
			r[l] = x << y
		case vpshrdq:
			r[l] = int64(uint64(x)>>v.imm) | y<<(64-v.imm)
		case vpermq:
			r[l] = b[v.imm>>(2*l)&3]
		case vpermt2q:
			r[l] = []quad{in[0], b}[x/4][x%4]
		case vpshufb:
			r[l] = in[0][l] & (1<<32 - 1)
			for i := 32; i < 64; i += 8 {
				if from := y >> i & 255; from < 128 {
					r[l] |= a[l&2+int(from>>3&1)] >> (from & 7 * 8) & 255 << i
				}
			}
			continue
		}
		if !has(v.lanes, l) || !on && v.lanes > allLanes {
			r[l] = in[0][l]
		}
	}
	return r
}

// sample draws from r, mostly at or near its ends, and often with equal low bits.
func sample(r ranges) (x quad) {
	end := rand.IntN(3)
	for l, s := range r {
		d := rand.Uint64N(uint64(s.hi-s.lo)+1) >> rand.IntN(64)
		x[l] = [3]int64{s.lo + int64(d), s.hi - int64(d), s.hi - int64(d)}[end]
		if y := [3]int64{x[l], x[l] | (1<<32 - 1), x[l] &^ (1<<32 - 1)}[rand.IntN(3)]; s.lo <= y && y <= s.hi {
			x[l] = y
		}
	}
	return x
}

func inside(t *testing.T, v *value, x quad) {
	t.Helper()
	for l, s := range v.ranges {
		if x[l] < s.lo || x[l] > s.hi {
			t.Fatalf("%s: %x in lane %d is not within %x", unit, x[l], l, s)
		}
	}
}

// Every instruction behind the values that the units carry keeps its stated range on operands in theirs. The columns on
// P-521, whose ranges rest on a cancellation, keep them on factors in their ranges.
func TestStatedRanges(t *testing.T) {
	seen := map[*value]bool{}
	var follow func(v *value)
	follow = func(v *value) {
		if seen[v] || v.op == arrives || v.loaded() {
			return
		}
		seen[v] = true
		for range 300 {
			drawn, in := map[*value]quad{}, []quad{}
			for _, x := range v.in {
				if _, ok := drawn[x]; !ok {
					drawn[x] = sample(x.ranges)
				}
				in = append(in, drawn[x])
			}
			inside(t, v, run(v, in, rand.IntN(2) == 0))
		}
		for _, x := range v.in {
			follow(x)
		}
	}
	followed := func(e element) element {
		for _, v := range e {
			follow(v)
		}
		return e
	}
	whole := func(c element) {
		for range 300 {
			known := map[*value]quad{}
			var get func(v *value) quad
			get = func(v *value) quad {
				if _, ok := known[v]; !ok && (v.op == arrives || v.loaded()) {
					known[v] = sample(v.ranges)
				} else if !ok {
					var in []quad
					for _, x := range v.in {
						in = append(in, get(x))
					}
					known[v] = run(v, in, true)
				}
				return known[v]
			}
			for _, v := range c {
				inside(t, v, get(v))
			}
		}
	}
	for _, p := range []ifmaField{*ifma384, *ifma521} {
		product, carry, carrySum, enter := p.product, p.carry, p.carrySum, p.twice.enter
		p.product = func(g *graph, a, b element, o offsets) element {
			c := product(g, a, b, o)
			if p.name == "521" {
				whole(c)
				argued(t, c, a, b, o)
				for _, v := range c {
					followed(v.in)
				}
				return c
			}
			return followed(c)
		}
		p.carry = func(g *graph, c element, o offsets) element { return followed(carry(g, c, o)) }
		p.carrySum = func(g *graph, c element) element { return followed(carrySum(g, c)) }
		p.twice.enter = func(g *graph, x element) element { return followed(enter(g, x)) }
		p.write()
	}
}

// argued repeats the argument in times521 with exact numbers: twelve low halves, and a high sum within 12 of the row's
// value over 2^52.
func argued(t *testing.T, c, a, b element, o offsets) {
	for k, v := range c {
		for l, s := range v.ranges {
			j, row := below521(k), new(big.Int)
			for i := range b {
				w := big.NewInt(a[(j-i+11)%11].ranges[l].hi)
				if i > j {
					w.Add(w, w)
				}
				row.Add(row, w.Mul(w, big.NewInt(b[i].ranges[l].hi)))
			}
			up := 52 - width521(j)
			if start := start521(o, l, k); s.lo > start-12<<52-12<<up || s.hi < start+12<<52+(row.Rsh(row, 52).Int64()+12)<<up {
				t.Fatalf("%s: column %d, lane %d", unit, k, l)
			}
		}
	}
}

// The checks of the units stop the generator.
func TestUnitsStop(t *testing.T) {
	for _, field := range []*ifmaField{ifma384, ifma521} {
		// above puts limb 0 of the nth carry just above r.
		above := func(p *ifmaField, n int, r func(k int) ranges) {
			p.carry = func(g *graph, c element, o offsets) element {
				c = field.carry(g, c, o)
				if n--; n == 0 {
					c[0].ranges[0].hi = r(0)[0].hi + 1
				}
				return c
			}
		}
		negation := func(p *ifmaField, x int64) { p.negation = append([]int64{x}, p.negation[1:]...); p.write() }
		slack := func(p *ifmaField, more int64) {
			p.slack[3] = 1 << 62
			for k := range p.limbs {
				p.slack[3] = min(p.slack[3], p.loose(k).hi-p.fresh(k).hi+more)
			}
			p.write()
		}
		for i, c := range []struct {
			why   string
			wrong func(p *ifmaField)
		}{
			{"beyond loose", func(p *ifmaField) { negation(p, p.fresh(0).hi-1) }},
			{"<nil>", func(p *ifmaField) { negation(p, p.fresh(0).hi) }},
			{"<nil>", func(p *ifmaField) { negation(p, p.loose(0).hi) }},
			{"beyond loose", func(p *ifmaField) { negation(p, p.loose(0).hi+1) }},
			{"beyond loose", func(p *ifmaField) { slack(p, 1) }},
			{"not within", func(p *ifmaField) { above(p, 1, p.allFresh); p.mul("mul") }},
			{"not within", func(p *ifmaField) { above(p, 2, p.twice.state); p.double() }},
			{"not within", func(p *ifmaField) { above(p, 4, p.allFresh); p.steps() }},
			{"not within", func(p *ifmaField) { above(p, 5, p.allFresh); p.steps() }},
			{"not within", func(p *ifmaField) {
				p.twice.enter = func(g *graph, x element) element {
					e := field.twice.enter(g, x)
					e[0].ranges[0].hi = p.twice.state(0)[0].hi + 1
					return e
				}
				p.double()
			}},
			{"another form", func(p *ifmaField) {
				p.product = func(g *graph, a, b element, o offsets) element { g.zero(); return field.product(g, a, b, o) }
				p.mul("mul")
			}},
		} {
			p := *field
			p.results = map[int][]int{}
			p.shared("")
			if why := stops(func() { c.wrong(&p) }); !strings.Contains(why, c.why) {
				t.Error(p.name, " ", i, ": ", why)
			}
		}
	}
	p := *ifma521
	p.plain.lift = all(513)
	if p.results = map[int][]int{}; !strings.Contains(stops(func() { p.shared("") }), "multiple of 32") {
		t.Error("a lift of 513")
	}
}

// The ranges begin as planes.go states them, and loops and sums with the widest that they can meet.
func TestRangesBegin(t *testing.T) {
	for _, field := range []*ifmaField{ifma384, ifma521} {
		p := *field
		var a, c element
		p.product = func(g *graph, x, y element, o offsets) element {
			if a == nil {
				a = x
			}
			return field.product(g, x, y, o)
		}
		p.carrySum = func(g *graph, x element) element { c = x; return field.carrySum(g, x) }
		p.results = map[int][]int{}
		p.shared("")
		for k := range p.limbs {
			fresh, loose := span{0, 1<<48 + 1<<45}, span{0, 3<<48 - 1}
			if w := width521(k); p.name == "521" {
				fresh, loose = span{0, 1<<w + 1<<13}, span{0, 2 * (1<<w - 1)}
			}
			state, most := p.twice.state(k), loose.hi
			for _, s := range state {
				most = max(most, s.hi)
			}
			wide := func(s span) int64 { return s.hi - s.lo }
			a = nil
			p.double()
			t0 := a[k].ranges[3]
			a = nil
			p.steps()
			p.sum()
			if p.fresh(k) != fresh || p.loose(k) != loose || t0 != state[2] || a[k].ranges[0] != loose || wide(a[k].ranges[2]) != loose.hi ||
				wide(c[k].ranges[0]) != most+2*loose.hi {
				t.Error(p.name, ": limb ", k)
			}
		}
	}
}
