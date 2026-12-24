package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"math/bits"
	"testing"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// runRows computes a graph with its loads, stores and masks, and fails where a value leaves its range. left has what the
// graph leaves in registers.
func runRows(t *testing.T, g *graph, memory map[string]int64, left map[int]words4) {
	known := map[*value]words4{}
	place := func(m Mem, l int) string { return fmt.Sprint(m.Base.Asm(), m.Disp+8*l) }
	get := func(v *value) (x words4) {
		for l := range x {
			switch {
			case v.op == "arrives":
				x[l] = left[v.reg][l]
			case v.words != nil:
				x[l] = int64(v.words[l%len(v.words)])
			case v.op == "VPBROADCASTQ":
				x[l] = memory[place(v.address, 0)]
			case v.loaded():
				x[l] = memory[place(v.address, l)]
			default:
				x[l] = known[v][l]
			}
		}
		return x
	}
	next := map[int]words4{}
	for _, v := range g.values {
		var old, a, b, out words4
		if n := len(v.in); n > 0 {
			old, a, b = get(v.in[0]), get(v.in[max(n-2, 0)]), get(v.in[n-1])
		}
		for l := range out {
			high, low := bits.Mul64(uint64(a[l]), uint64(b[l]))
			switch v.op {
			case "store":
				memory[place(v.address, l)] = b[l]
				continue
			case "leave":
				next[v.to] = b
				continue
			case "VPXORQ":
			case "VPADDQ":
				out[l] = a[l] + b[l]
			case "VPSUBQ":
				out[l] = a[l] - b[l]
			case "VPERMQ":
				out[l] = b[v.imm>>(2*l)&3]
			case "VALIGNQ":
				out[l] = [2]words4{b, a}[(l+v.imm)/4][(l+v.imm)%4]
			case "VPSLLQ":
				out[l] = b[l] << v.imm
			case "VPSRLQ":
				out[l] = int64(uint64(b[l]) >> v.imm)
			case "VPSRAQ":
				out[l] = b[l] >> v.imm
			case "VPANDQ":
				out[l] = a[l] & b[l]
			case "VPSLLVQ":
				out[l] = a[l] << b[l]
			case "VPERMT2Q":
				out[l] = [2]words4{old, b}[a[l]/4][a[l]%4]
			case "VPSHUFB":
				out[l] = old[l]&(1<<32-1)*int64(oneIf(v.onto)) | a[l]&(1<<16-1)<<32
			case "VPMADD52LUQ":
				out[l] = old[l] + int64(low&mask52)
			case "VPMADD52HUQ":
				out[l] = old[l] + int64(high<<12|low>>52)
			default:
				t.Fatal(v.op)
			}
			if !has(v.mask, l) && v.mask != byteMask && v.op != "VPXORQ" {
				out[l] = old[l]
			}
			if r := v.ranges[l]; r.lo != pad.lo && (out[l] < r.lo || out[l] > r.hi) {
				t.Fatalf("%s: %x is not within %x", v.op, out[l], r)
			}
		}
		known[v] = out
	}
	for r, x := range next {
		left[r] = x
	}
}

// The steps of the chain are their formulas, on limbs at the ends of their ranges too.
func TestLine384(t *testing.T) {
	num := big.NewInt
	mod := func(x *big.Int) *big.Int { return x.Mod(x, p384) }
	for turn := range 400 {
		memory, left := map[string]int64{}, map[int]words4{}
		at := func(base Register, i, k int) string { return fmt.Sprint(base.Asm(), 64*i+32*(k%2)+8*(k/2)) }
		row := func(base Register, i int) *big.Int {
			x := num(0)
			for k := range 8 {
				x.Add(x, new(big.Int).Lsh(num(memory[at(base, i, k)]), uint(48*k)))
			}
			return mod(x)
		}
		fill := func(base Register, i int, s span) *big.Int {
			for k := range 8 {
				memory[at(base, i, k)] = []int64{s.lo, s.hi, s.lo + noise.Int63n(s.hi-s.lo)}[[]int{noise.Intn(3), 0, 1, noise.Intn(2)}[turn/2%4]]
			}
			return row(base, i)
		}
		held := func(r, i int) {
			for h := range 2 {
				left[r+h] = words4{memory[at(R9, i, h)], memory[at(R9, i, h+2)], memory[at(R9, i, h+4)], memory[at(R9, i, h+6)]}
			}
		}
		X, N, Z, f2, f3, f1 := fill(R9, lineX, lineSpan(lineX)), fill(R9, lineN, lineSpan(lineN)), fill(R9, lineZ, lineSpan(lineZ)),
			fill(R9, lineF2, lineSpan(lineF2)), fill(R9, lineF3, lineSpan(lineF3)), fill(R9, lineA, lineSpan(lineA))
		x, n := fill(R9, linePoint, fresh384(0)), fill(R9, linePoint+1, fresh384(0))
		g := line384{&rows{graph: newGraph()}}
		g.keep(lineB, g.moved(g.get(R9, lineA, lineSpan(lineA))))
		runRows(t, g.graph, memory, left)
		held(0, lineN)
		held(2, lineA)
		held(4, lineB)
		v := map[string]*big.Int{"X": X, "N": N, "Z": Z, "f1": f1, "f2": f2, "f3": f3, "x": x, "n": n}
		if g = (line384{&rows{graph: newGraph()}}); turn%2 == 0 {
			g.double()
			workOut(formulas(doubleLine384), p384, v, nil)
		} else {
			g.addition(fresh384(0))
			workOut(formulas(addLine384), p384, v, nil)
		}
		want := [6]*big.Int{v["X"], v["N"], v["Z"], v["f2"], v["f3"], v["f1"]}
		runRows(t, g.graph, memory, left)
		for r, i := range []int{lineC, lineA, lineB} {
			for k := range 8 {
				memory[at(R9, i, k)] = left[2*r+k%2][k/2]
			}
		}
		for i, w := range want {
			if row(R9, i).Cmp(w) != 0 {
				t.Fatal("row ", i, " is wrong in turn ", turn)
			}
		}
		if row(R9, lineC).Cmp(want[1]) != 0 || row(R9, lineB).Cmp(mod(new(big.Int).Lsh(want[5], 192))) != 0 {
			t.Fatal("a held row is wrong")
		}
	}
}

// The steps of the chain on P-521 are their formulas too.
func TestRows521(t *testing.T) {
	p, names := elliptic.P521().Params().P, []string{rowX: "X", rowN: "N", rowZ: "Z", rowU: "U", rowV: "V", rowF: "F"}
	for turn := range 200 {
		memory, left, v := map[string]int64{}, map[int]words4{}, map[string]*big.Int{}
		key := func(m Mem) string { return fmt.Sprint(m.Base.Asm(), m.Disp) }
		number := func(at func(k int) Mem) *big.Int {
			x := new(big.Int)
			for i, k := range ifma521.limb {
				x.Add(x, new(big.Int).Lsh(big.NewInt(memory[key(at(k))]), uint(ifma521.at[i])))
			}
			return x.Mod(x, p)
		}
		fill := func(at func(k int) Mem, most func(k int) int64) *big.Int {
			for k := range 11 {
				memory[key(at(k))] = []int64{0, most(k), noise.Int63n(most(k))}[[]int{noise.Intn(3), 0, 1, noise.Intn(2)}[turn/2%4]]
			}
			return number(at)
		}
		row := func(i int) func(k int) Mem { return func(k int) Mem { return rowAt(i, 10-k) } }
		for i, name := range names {
			v[name] = fill(row(i), func(k int) int64 { return stateMost(i, k) })
			memory[key(rowAt(i, 11))] = noise.Int63() // the pad
		}
		for h, name := range []string{"x", "n"} {
			v[name] = fill(func(k int) Mem { return pointAt(h, k) }, func(k int) int64 { return addend521(h, k).hi })
		}
		for w := range 24 {
			x := left[w/4]
			x[w%4] = memory[key(rowAt([]int{rowN, rowU}[w/12], w%12))]
			left[w/4] = x
		}
		g := &rows{graph: newGraph(), when: make([][2]int, 18)}
		if turn%10 == 8 {
			s := g.state()
			v["c"] = v["Z"]
			z := g.carry(s[rowZ])
			g.start(g.carry(s[rowX]), g.carry(s[rowN]), z, z)
			workOut(formulas(startRows521), p, v, nil)
		} else if X, N, Z := g.double(turn%2 == 1); turn%2 == 0 {
			workOut(formulas(doubleRows521), p, v, nil)
		} else {
			workOut(formulas(doubleRows521), p, v, nil)
			point := func(h int) func(int) *value {
				return func(k int) *value { return g.graph.spread(pointAt(h, k), addend521(h, k)) }
			}
			g.addition(X, N, Z, point(0), point(1))
			workOut(formulas(addRows521), p, v, nil)
		}
		runRows(t, g.graph, memory, left)
		for w := range 24 {
			memory[key(rowAt([]int{rowT, rowU}[w/12], w%12))] = left[w/4][w%4]
		}
		for i, name := range append(names, "N") {
			if number(row(i)).Cmp(v[name]) != 0 {
				t.Fatal(name, " is wrong in turn ", turn)
			}
		}
	}
}
