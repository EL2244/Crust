package main

import (
	"crypto/elliptic"
	"math/big"
	"math/rand"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// evaluate runs the program of the windows on numbers, for the digits of k, and returns the entries and the scale.
func (m *laneProgram) evaluate(x, y, z *big.Int, digit func(window int) (a, b int)) (entries [4 * (rows521v + 1)][2]*big.Int) {
	p := elliptic.P521().Params().P
	value, tables := map[*quad][4]*big.Int{m.point: {x, y, z}}, map[int]map[int]*big.Int{}
	sum := func(t tally) *big.Int {
		s := new(big.Int)
		for _, a := range t {
			map[bool]func(x, y *big.Int) *big.Int{false: s.Add, true: s.Sub}[a.minus](s, value[a.of][a.lane])
		}
		return s.Mod(s, p)
	}
	for _, d := range m.deeds {
		if d.kind == "pack" {
			tables[d.n] = map[int]*big.Int{}
		}
		for l := range 4 {
			set := func(q *quad, x *big.Int) {
				v := value[q]
				v[l] = x.Mod(x, p)
				value[q] = v
			}
			switch d.kind {
			case "mul", "sqr":
				set(d.out[0], new(big.Int).Mul(sum(d.in[0][l]), sum(d.in[len(d.in)-1][l])))
			case "hold":
				set(d.out[0], sum(d.in[0][l]))
			case "pack":
				for i, q := range d.in {
					tables[d.n][oddIn[i][l]] = sum(q[l])
				}
			case "entries":
				entries[4*d.n+l] = [2]*big.Int{sum(d.in[0][l].less(d.in[1][l])), sum(d.in[2][l].and(d.in[2][l]).less(d.in[3][l], d.in[3][l]))}
			case "pick":
				for i, q := range d.out {
					a, b := digit(8*d.n + 4*(i%2) + l)
					s := new(big.Int)
					for _, t := range d.picks[i/2] {
						table := max(t, -t)
						n := map[int]int{xOfP: b, yOfP: b, xOfQ: a, yOfQ: a}[table]
						if n < 0 && table >= yOfP {
							t = -t
						}
						s.Add(s, new(big.Int).Mul(big.NewInt(int64(t/table)), tables[table][max(n, -n)]))
					}
					set(q, s)
				}
			}
		}
	}
	return entries
}

// TestWindows521 compares the entries with multiples of a point. The scale is a product of all denominators.
func TestWindows521(t *testing.T) {
	curve := elliptic.P521()
	n, p := curve.Params().N, curve.Params().P
	px, py := curve.ScalarBaseMult([]byte{7, 7})
	z := new(big.Int).Rand(noise, p)
	scaled := func(x *big.Int, by *big.Int, e int64) *big.Int {
		s := new(big.Int).Exp(by, big.NewInt(e), p)
		return s.Mod(s.Mul(s, x), p)
	}
	for turn := range 20 { // all pairs of a and b
		digit := func(w int) (a, b int) { i := (52*turn + w) % 1024; return 2*(i/32) - 31, 2*(i%32) - 31 }
		entries := windows521v().evaluate(scaled(px, z, 2), scaled(py, z, 3), z, digit)
		F := entries[windows521+1][0]
		for w := range windows521 + 1 {
			a, b := digit(w)
			d := big.NewInt(int64(map[bool]int{true: 32*a + b, false: -1}[w < windows521]))
			x, y := curve.ScalarMult(px, py, d.Mod(d, n).Bytes())
			if F.Sign() == 0 || scaled(x, F, 2).Cmp(entries[w][0]) != 0 || scaled(y.Lsh(y, 1), F, 3).Cmp(entries[w][1]) != 0 {
				t.Fatalf("entry %d is not [32·%d + %d]P", w, a, b)
			}
		}
	}
}

// runTimes521 says whether the text finds [k]P, with no limb above a unit in a product of the windows.
func runTimes521(c *x86, k *big.Int, look func(label string)) bool {
	curve, units := elliptic.P521(), 0
	px, py := curve.ScalarBaseMult(new(big.Int).Rand(noise, curve.Params().N).Bytes())
	return c.routine(routineNamed("fastp521avx2_times"), k, px, py, new(big.Int).Rand(noise, curve.Params().P), func(label string) {
		look(label)
		for _, r := range map[string][]string{"Lavx2lanes521mul": {"SI", "DX"}, "Lavx2lanes521sqr": {"SI"}}[label] {
			for i := 0; i < quadBytes; i += 4 {
				limb := int(int32(c.at(int(c.reg[r]) + i)))
				units = max(units, (max(limb, -limb)+unit521-1)/unit521)
			}
		}
	}) && units <= 1
}

func TestTimesAVX2(t *testing.T) {
	num := big.NewInt
	half := new(big.Int).Lsh(num(1), 520)
	onePath(t, timesAVX2, "fastp521avx2_times", half, new(big.Int).Sub(half, num(1)), new(big.Int).Add(half, num(1)), num(3), num(1023), num(1024),
		num(1025), new(big.Int).Div(half, num(1023)), new(big.Int).Div(half, num(33)), new(big.Int).Div(half, num(3)))
	forgets(t, timesAVX2, "fastp521avx2_times", "windows")
	for c, i := newX86(timesAVX2, "fastp521avx2_times"), 0; i < 3; i++ {
		if k := new(big.Int).Rand(noise, elliptic.P521().Params().N); !runTimes521(c, k, func(string) {}) {
			t.Errorf("not [%x]P, or a limb is too large", k)
		}
	}
}

// TestChainForgets521 puts other bytes where the windows have worked. Nothing that the chain loads or makes may show it.
func TestChainForgets521(t *testing.T) {
	defer func(was *rand.Rand) { noise = was }(noise)
	entries, _ := windows521v().place()
	c, seen := newX86(timesAVX2, "fastp521avx2_times"), [2]uint64{}
	for i := range seen {
		noise = rand.New(rand.NewSource(5))
		runTimes521(c, big.NewInt(12345), func(label string) {
			if label == "chain" {
				rand.New(rand.NewSource(int64(i))).Read(c.mem[c.reg["R12"]:][:entries])
				c.values, c.vec[0] = 0, [4]uint64{uint64(i)}
			}
		})
		seen[i] = c.values
	}
	if seen[0] != seen[1] {
		t.Error("a register holds what the windows have left")
	}
}

// TestSlopeFormulas runs the lines of gen/slope521.go on numbers, in the order of the chain.
func TestSlopeFormulas(t *testing.T) {
	curve, num := elliptic.P521(), big.NewInt
	p, n := curve.Params().P, curve.Params().N
	for range 20 {
		v := map[string]*big.Int{"F": new(big.Int).Rand(noise, p), "C": num(1), "Z": new(big.Int).ModInverse(num(2), p), "one": num(1)}
		run := func(text string) { workOut(formulas(text), p, v, nil) }
		point := func(k *big.Int) { v["px"], v["py"] = curve.ScalarBaseMult(new(big.Int).Mod(k, n).Bytes()) }
		// is says that (X, Y, Zk) is [k]G at the scale F, with the right tangent if there is one.
		is := func(what string, k *big.Int, text string, tangent bool) {
			point(k)
			run(text + "; s = F*Zk; ss = s*s; sss = ss*s; dx = px*ss - X; dy = py*sss - Y; dν = 3*X*X - 3*ss*ss + 2*ν")
			if v["dx"].Sign() != 0 || v["dy"].Sign() != 0 || tangent && v["dν"].Sign() != 0 {
				t.Fatal(what)
			}
		}
		entry := func() *big.Int {
			d := new(big.Int).Rand(noise, n)
			point(d)
			run("FF = F*F; FFF = FF*F; x = px*FF; y2 = 2*py*FFF")
			return d
		}
		k := entry()
		run(slopeStart)
		v["third"] = new(big.Int).ModInverse(num(3), p)
		for range 2 {
			is("state", k, "X ~ X3; Y ~ Y0; Zk = 2*C*Z", true)
			run(slopeTangent + slopeFinish + "H0 ~ h")
			for i := range 9 {
				k.Mul(k, num(-2))
				if run(slopeHead + "X = 4*W*third"); i%2 == 0 {
					run(slopeNextZ + "Zk = 2*Y0*Z; Y1 ~ Y;" + slopeHalf + "H1 ~ h")
				} else {
					run(slopeTwoY + "Zk = 2*C*Z; Y0 ~ Y;" + slopeHalf + "H0 ~ h")
				}
				is("doubling", k, "", true)
				run(slopeFinish)
			}
			run(slopeTwoY + slopeTenth)
			is("tenth doubling", k.Mul(k, num(-2)), "X ~ X1; Y ~ Y1; Zk = 2*z", false)
			k.Add(k, entry())
			run(slopeAdd + ";" + slopeResume)
		}
		is("sum", k, "X ~ X3; Y ~ Y0; Zk = 2*C*Z", true)
		is("end", k, slopeNextZ+slopeEnd+"Zk ~ Z; F ~ one", false)
	}
}

// TestTimesAVX2Refuses changes a table, constants, ranges and an order.
func TestTimesAVX2Refuses(t *testing.T) {
	const outside, result = "is not within", "a wrong result"
	wrong := func(why string, change func() (back func())) {
		t.Helper()
		defer change()()
		refuses(t, why, func() {
			require(runTimes521(newX86(timesAVX2, "fastp521avx2_times"), new(big.Int).Rand(noise, elliptic.P521().Params().N), func(string) {}), result)
		})
	}
	wrong(result, func() func() {
		oddIn[1], oddIn[2] = oddIn[2], oddIn[1]
		return func() { oddIn[1], oddIn[2] = oddIn[2], oddIn[1] }
	})
	for y, was := range map[string]int64{"Y0": raise["Y0"], "Y1": raise["Y1"]} {
		wrong(outside, func() func() { raise[y] = 1 << 35; return func() { raise[y] = was } })
	}
	for i := range 9 {
		wrong(outside, func() func() {
			was := closed
			closed[i] = closed[i].down(1)
			return func() { closed = was }
		})
	}
	wrong("order", func() func() {
		order := orders["avx2chain521mul0"]
		last := len(order) - 1
		order[0], order[last] = order[last], order[0]
		return func() { order[0], order[last] = order[last], order[0] }
	})
	u := int64(unit58)
	refuses(t, outside, func() { columnsOf(upTo(4*u, 0, 4*u, 0), &closed) })
	refuses(t, outside, func() { b := closed.times(8); columnsOf(closed, &b) })
	refuses(t, outside, func() { columnsOf(closed.times(4), nil) })
	refuses(t, outside, func() { columnsOf(upTo(0, 0, 0, 1<<59), nil) })
	refuses(t, outside, func() { downOf([]extent{between(-1, 0)}, 1) })
	refuses(t, "too large to carry", func() { m := windows521v(); l := m.point.lane(0); m.carry(four{l.by(7)}) })
	refuses(t, "an empty lane", func() { windows521v().point.lane(3) })
	refuses(t, outside, func() {
		c := newChain521(x86File())
		c.holds["H1"], c.forms["h*"], c.forms["y*"] = upTo(1, 1, 1, 1), asFirst, asSquared
		c.around("Y1")
	})
	refuses(t, "another block", func() {
		c := newChain521(x86File())
		c.open()
		x := c.zero()
		c.open()
		c.add(x, x)
	})
	refuses(t, "not the product", func() { c := newChain521(x86File()); c.follows(slopeResume); c.sqr("q") })
	refuses(t, "left out", func() { c := newChain521(x86File()); c.follows(slopeResume); c.follows(slopeAdd) })
	refuses(t, "has not followed", func() { newChain521(x86File()).point(aboveR(1), rowsOfFinish()) })
	refuses(t, "has not followed", func() { newChain521(x86File()).point(aboveR(0), rowsOfHead()) })
}

// TestSplitColumns521 runs products and squares on words at the ends of their ranges. The columns have to lie in what
// columnsOf gives, and to reach its upper ends where all halves are greatest; all endings have to be right modulo p.
func TestSplitColumns521(t *testing.T) {
	p, top := elliptic.P521().Params().P, int64(unit58+1<<40-1)
	natural, widest := upTo(top, top, top, top), upTo(top, 3*top+2, top, 3*top+2) // as W
	signed := natural.each(func(_ int, e extent) extent { return e.or(between(-unit58, 0)) })
	const a, b, from, to = 4096, 4096 + 128, 4096 + 256, 4096 + 512
	for _, kind := range []struct {
		square, from, fast bool
		a, b               box
		up                 int // of b
	}{{a: natural, b: natural}, {a: natural, b: natural, fast: true}, {a: natural, b: natural, up: 1}, {a: natural, b: widest}, {square: true, a: natural}, {square: true, from: true, a: signed}, {square: true, from: true, fast: true, a: signed}} {
		var bounds [7][]extent
		c := newX86(func(f *file) {
			c := newChain521(f)
			c.unit("test")
			x := splitAt(byteAt(a, R12), kind.a)
			if kind.square { // the words come in order
				x8 := split{c.up(x[0], 3), c.up(x[1], 3), c.reg(x[2])}
				c.toSquare(c.slot("a"), x8, nil, nil)
				c.square(c.slot("a"), kind.a)
			} else {
				c.set("a", asFirst, x, 0)
				c.set("b", asSecond, splitAt(byteAt(b, R12), kind.b), kind.up)
				c.follows("x = a*b")
				c.mulHere("a", "b")
			}
			for i, x := range c.cols {
				bounds[i] = x.r
				c.put(x, byteAt(from+32*i, R12))
			}
			e := ending{from: kind.from, fast: kind.fast}
			if terms := aboveSquare(kind.a); kind.from {
				e.terms = &terms
			}
			for k, w := range c.carry(c.halve(c.close(e)), true) {
				c.put(w, byteAt(to+32*k, R12))
			}
			c.end()
			f.JMP(unitAt("out"))
		})
		for turn := range 200 {
			number := func(at int, r box, inOrder bool) *big.Int {
				x := new(big.Int)
				for i := 8; i >= 0; i-- {
					w, place := r[i].hi, map[bool]int{true: i, false: i%2*4 + i/2 + i/8*4}[inOrder]
					if turn > 0 && noise.Intn(2) == 0 {
						w = []*big.Int{r[i].lo, big.NewInt(r[i].lo.Int64() + mask29), big.NewInt(r[i].hi.Int64() - mask29)}[noise.Intn(3)]
					}
					c.put(at+8*place, uint64(w.Int64()))
					x.Add(x.Lsh(x, 58), w)
				}
				return x
			}
			x := number(a, kind.a, kind.square)
			y := x
			if !kind.square {
				y = number(b, kind.b, false)
				y.Lsh(y, uint(kind.up))
			}
			c.reg["R12"], c.reg["DI"], c.reg["R14"], c.reg["R15"] = 0, 8192, 57, mask29
			c.run(func(string) {})
			for i, r := range bounds {
				for l, e := range r {
					got := new(big.Int).SetUint64(c.at(from + 32*i + 8*l))
					over := got.Sub(e.hi, got).And(got, word64.hi) // sums wrap
					if over.Cmp(new(big.Int).Sub(e.hi, e.lo)) > 0 || turn == 0 && !kind.from && kind.up == 0 && i != 5 && over.Sign() != 0 {
						t.Fatalf("%+v: column %d, lane %d is %x below %x", kind, i, l, over, e.hi)
					}
				}
			}
			if x.Mul(x, y); kind.from {
				x.Neg(x)
			}
			for i := range 9 {
				x.Sub(x, new(big.Int).Lsh(new(big.Int).SetUint64(c.at(to+8*(i%2*4+i/2+i/8*4))), uint(58*i+1)))
			}
			if x.Mod(x, p).Sign() != 0 {
				t.Fatalf("%+v: a wrong result", kind)
			}
		}
	}
}
