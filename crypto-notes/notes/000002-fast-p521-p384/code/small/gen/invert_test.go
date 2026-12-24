package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// plain takes divsteps on whole numbers, as chapter 7 states them, and keeps the matrix of the last call.
type plain struct {
	f, g       *big.Int
	c, i       int
	threes     bool
	u, v, q, r int64
}

func (p *plain) steps(n int) {
	p.u, p.v, p.q, p.r = 1, 0, 0, 1
	for range n {
		odd := p.g.Bit(0) == 1
		swap, sign, increment := odd && p.c >= 0, int64(1), 1
		if p.threes && p.i%3 < 2 || !p.threes && swap {
			sign = -1
		}
		if p.threes && p.i%3 == 0 {
			increment = 0
		}
		g, q, r := new(big.Int).Set(p.g), p.q, p.r
		if odd {
			g.Add(g, new(big.Int).Mul(p.f, big.NewInt(sign)))
			q, r = q+sign*p.u, r+sign*p.v
		}
		if swap {
			p.f, p.u, p.v, p.c = p.g, p.q, p.r, -p.c
		} else {
			p.c += increment
		}
		p.g, p.q, p.r, p.u, p.v, p.i = g.Rsh(g, 1), q, r, 2*p.u, 2*p.v, p.i+1
	}
}

func times(x *big.Int, k int64) *big.Int { return new(big.Int).Mul(x, big.NewInt(k)) }

// join adds up limbs of width bits, each a signed word, and cut writes x so, with the sign in the last.
func join(n, width int, get func(i int) uint64) *big.Int {
	x := new(big.Int)
	for i := n - 1; i >= 0; i-- {
		x.Lsh(x, uint(width)).Add(x, big.NewInt(int64(get(i))))
	}
	return x
}
func cut(x *big.Int, n, width int, put func(i int, limb uint64)) {
	for i := range n {
		rest := new(big.Int).Rsh(x, uint(width*i))
		if i < n-1 {
			rest.And(rest, new(big.Int).SetUint64(1<<width-1))
		}
		put(i, rest.And(rest, new(big.Int).SetUint64(1<<64-1)).Uint64())
	}
}

const slotD, slotA, slotB, nextInstruction = 20, 19, 4, 12345

// callInvert lays out a call of INVERT for x modulo m, as fastp_new_modulus does, with the slots d, a and b. All other
// registers hold noise.
func callInvert(c *x86, x, m, start *big.Int, public bool) {
	for _, r := range GeneralPurpose.Registers() {
		c.reg[name(r)] = noise.Uint64()
	}
	for i := range c.vec {
		c.vec[i] = [4]uint64{noise.Uint64(), noise.Uint64(), noise.Uint64(), noise.Uint64()}
		c.reg[fmt.Sprint("K", i%8)] = noise.Uint64()
	}
	d, a, b := slotD, atR14+slotA*slot, atR14+slotB*slot
	store := func(at, width int, x *big.Int) { cut(x, 9, width, func(i int, w uint64) { c.put(at+8*i, w) }) }
	store(a, 64, x)
	store(b, 64, m)
	store(b+8*layout("LIMBS"), 60, m)
	store(b+8*layout("START"), 60, start)
	two64 := new(big.Int).Lsh(big.NewInt(1), 64)
	c.put(b+72, -new(big.Int).ModInverse(m, two64).Uint64())
	c.reg["SI"], c.reg["DX"], c.reg["CX"] = uint64(a), uint64(b), 9+16*bit(public)
	c.reg["R14"], c.reg["R15"] = atR14, nextInstruction
	c.reg["R11"] = uint64(passes(m.BitLen())<<11|d*slot/8) << 16
}

// eachInput gives numbers below m: the ends, those with long runs of one kind of step, and others. It goes through
// them as secret and then as public inputs.
func eachInput(try func(x, m *big.Int, public bool)) {
	numbersBelow(func(x, m *big.Int) { try(x, m, false) })
	numbersBelow(func(x, m *big.Int) { try(x, m, true) })
}

func numbersBelow(try func(x, m *big.Int)) {
	random, one := rand.New(rand.NewSource(1)), big.NewInt(1)
	for _, curve := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
		for _, m := range []*big.Int{curve.Params().P, curve.Params().N} {
			try(new(big.Int), m)
			try(new(big.Int).Lsh(one, uint(m.BitLen()-1)), m)
			for i := 0; i < m.BitLen(); i += 47 {
				power := new(big.Int).Lsh(one, uint(i))
				try(power, m)
				try(new(big.Int).Sub(m, power), m)
				try(new(big.Int).Rand(random, m), m)
			}
		}
	}
}

// updated says whether to is (u·d + v·e)/2^k modulo m, and at most m above it.
func updated(to, d, e *big.Int, u, v int64, k int, m *big.Int) bool {
	j := new(big.Int).Lsh(to, uint(k))
	j.Sub(j, times(d, u)).Sub(j, times(e, v))
	j, rest := j.DivMod(j, m, new(big.Int))
	return rest.Sign() == 0 && j.Sign() >= 0 && j.BitLen() <= k
}

// ends says whether the unit leaves ±d/over modulo m in [0, 2m), by the sign of f, and the registers for reduce.
func ends(c *x86, p *plain, d *big.Int, over int64, m *big.Int) bool {
	for r, want := range map[string]int{"DI": atR14 + slotD*slot, "DX": atR14 + slotB*slot, "R8": atR14 + scratchAt,
		"R14": atR14, "R15": nextInstruction} {
		if c.reg[r] != uint64(want) {
			return false
		}
	}
	z := join(18, 32, func(i int) uint64 { return uint64(uint32(c.at(int(c.reg["SI"]) + 4*i))) })
	rest := times(z, over)
	rest.Sub(rest, times(d, int64(1-2*int(p.f.Bit(1)))))
	return z.Sign() >= 0 && z.Cmp(times(m, 2)) < 0 && rest.Mod(rest, m).Sign() == 0
}

// begins says whether d is 0 and e is twice start.
func begins(d, e, start *big.Int) bool { return d.Sign() == 0 && e.Cmp(times(start, 2)) == 0 }

// far returns ±(k·m − 1): as far as d and e may go.
func far(m *big.Int, k, turn int) (d, e *big.Int) {
	x := times(m, int64(k))
	x.Sub(x, big.NewInt(1))
	return times(x, int64(1-turn&2)), times(x, int64(1-turn<<1&2))
}

// farthest returns a d within k·m from which the end makes the least or the greatest (±d + t·m)/over, for t ≥ least.
func farthest(p *plain, m *big.Int, k, least, over int64, turn int) *big.Int {
	sign, t := int64(-1), least
	if turn&2 != 0 {
		sign, t = 1, least+over-1
	}
	x := times(m, sign*k)
	for x.Sub(x, big.NewInt(sign)); new(big.Int).Mod(new(big.Int).Add(x, times(m, t)), big.NewInt(over)).Sign() != 0; {
		x.Sub(x, big.NewInt(sign))
	}
	return times(x, int64(1-2*int(p.f.Bit(1))))
}

// The text of invert follows the plain steps group by group. In every other run, d and e are put at their bounds. On a
// public input it stops once g is zero.
func TestInvert(t *testing.T) {
	s, c, turn := invert30, newX86(invert), 0
	lane := func(l int) *big.Int {
		return join(limbs30, 30, func(i int) uint64 { return c.at(c.address(limb(i, l))) })
	}
	setLane := func(l int, x *big.Int) {
		cut(x, limbs30, 30, func(i int, w uint64) { c.put(c.address(limb(i, l)), w) })
	}
	eachInput(func(x, m *big.Int, public bool) {
		turn++
		start := new(big.Int).Sub(m, big.NewInt(1))
		callInvert(c, x, m, start, public)
		limbs, words := plain{f: m, g: x}, plain{f: m, g: x, u: 1 << s.steps, r: 1 << s.steps} // the limbs are a group behind
		var d, e *big.Int
		var before plain
		groups, last := 0, false
		c.run(func(label string) {
			if label != "group" && label != "last" || last {
				return
			}
			if groups == 0 && !begins(lane(laneD), lane(laneE), start) {
				t.Fatal("the start", x, m)
			}
			if stop := groups == s.groups(passes(m.BitLen())) || public && groups > 0 && limbs.g.Sign() == 0; stop != (label == "last") {
				t.Fatal("the exit", groups, x, m, public)
			}
			if groups > 0 && !(updated(lane(laneD), d, e, before.u, before.v, s.steps, m) && updated(lane(laneE), d, e, before.q, before.r, s.steps, m)) {
				t.Fatal("d, e", groups, x, m)
			}
			got := fmt.Sprint(int32(c.reg["AX"]), int64(c.reg["BX"]), int32(c.reg["CX"]), int64(c.reg["DX"]), int64(c.reg["R12"]),
				c.reg["R8"]&(1<<s.steps-1), c.reg["R9"]&(1<<s.steps-1), lane(laneF), lane(laneG))
			low := big.NewInt(1<<s.steps - 1)
			want := fmt.Sprint(words.u, words.v, words.q, words.r, words.c, new(big.Int).And(words.f, low), new(big.Int).And(words.g, low), limbs.f, limbs.g)
			if got != want {
				t.Fatal("group ", groups, ": ", got, " for ", want)
			}
			if turn%2 == 0 && groups > 0 {
				if d, e = far(m, groups+1, turn/2); label == "last" {
					d = farthest(&limbs, m, int64(s.mostD()), int64(s.least>>23), 128, turn/2)
				}
				setLane(laneD, d)
				setLane(laneE, e)
			}
			d, e, before, last = lane(laneD), lane(laneE), words, label == "last"
			if !last {
				limbs = words
				words.steps(s.steps)
				groups++
			}
		})
		if !last || groups+1 > int(s.mostD()) || !ends(c, &limbs, d, 128, m) {
			t.Fatal("the end", groups, x, m)
		}
	})
	// The widest sums: limbs of 31 bits and the largest rows.
	m, k := elliptic.P521().Params().P, int64(1)<<s.steps
	for _, row := range [][2]int64{{-k, 0}, {1 - k, -1}, {k - 1, 1}, {1, k - 1}} {
		var d *big.Int
		callInvert(c, m, m, m, false)
		c.run(func(label string) {
			if label == "group" && d == nil {
				c.reg["AX"], c.reg["BX"] = uint64(uint32(row[0])), uint64(row[1])
				for i := range limbs30 {
					c.put(c.address(limb(i, laneD)), 1<<31-1)
					c.put(c.address(limb(i, laneE)), 1<<31-1)
				}
				d = lane(laneD)
			} else if c.stop = label == "group"; c.stop && !updated(lane(laneD), d, d, row[0], row[1], s.steps, m) {
				t.Error("a sum", row)
			}
		})
	}
}

// The text of invert52 does so pass by pass. Some runs begin with a counter beyond its byte.
func TestInvert52(t *testing.T)  { testInvert52(t, invert52, "invert52") }
func TestInvert128(t *testing.T) { testInvert52(t, invert128, "invert128") }

func testInvert52(t *testing.T, unit func(*file), name string) {
	s, c, turn := numbers52, newX86(unit, name), 0
	narrow := name == "invert128"
	inMemory := func(j, l int) int { return atR14 + limbOfD(j).Disp + 8*(l-laneD) }
	lane := func(l int) *big.Int {
		return join(limbs52, 52, func(j int) uint64 {
			if narrow && l >= laneD {
				return c.at(inMemory(j, l)) - bias51*bit(j == limbs52-1)
			}
			return c.vec[firstLimb+j][l] - bias51*bit(j == limbs52-1)
		})
	}
	setLane := func(l int, x *big.Int) {
		cut(x, limbs52, 52, func(j int, w uint64) {
			if w += bias51 * bit(j == limbs52-1); narrow {
				c.put(inMemory(j, l), w)
			} else {
				c.vec[firstLimb+j][l] = w
			}
		})
	}
	eachInput(func(x, m *big.Int, public bool) {
		turn++
		start := new(big.Int).Sub(times(m, 2), big.NewInt(1))
		callInvert(c, x, m, start, public)
		c.reg["R8"] = uint64(c.address(scratch(0)))
		limbs := plain{f: times(m, 2), g: times(x, 2)}
		words := plain{f: m, g: x, threes: true, u: 1 << 50, r: 1 << 50, c: []int{0, 0, 0, 64, -63, 65, -64, 99, -98, 400, -400}[turn%11]}
		var d, e *big.Int
		var before plain
		turns, sign := 0, int64(1) // of the words; the first matrix is positive
		c.run(func(label string) {
			if label != "pass" && label != "done" {
				return
			}
			if turns == 0 && !begins(lane(laneD), lane(laneE), start) {
				t.Fatal("the start", x, m)
			}
			if stop := turns == s.updates(passes(m.BitLen())) || public && turns > 0 && limbs.g.Sign() == 0; stop != (label == "done") {
				t.Fatal("the exit", turns, x, m, public)
			}
			if turns == 0 && words.c != 0 {
				inByte := max(-s.cut, min(words.c, s.cut+1))
				c.reg["R10"], c.reg["AX"] = uint64(128-inByte), uint64(-max(words.c-inByte, inByte-words.c))
			} else if k := 4*int64(bit(turns == 1)) - 2; turns > 0 && !(updated(lane(laneD), d, e, k*before.u, k*before.v, 52, m) &&
				updated(lane(laneE), d, e, k*before.q, k*before.r, 52, m)) {
				t.Fatal("d, e", turns, x, m)
			}
			counter, low := 128-int(uint8(c.reg["R10"])), big.NewInt(1<<s.count[0]-1)
			counter -= int(int64(c.reg["AX"])) * (1 - 2*int(bit(counter < 0)))
			got := fmt.Sprint(counter, c.reg["R8"]>>6, c.reg["R11"]-s.markerOf(0), lane(laneF), lane(laneG))
			want := fmt.Sprint(words.c, new(big.Int).And(times(words.f, sign), low), times(new(big.Int).And(times(words.g, sign), low), 64), limbs.f, limbs.g)
			if got != want {
				t.Fatal("pass ", turns, ": ", got, " for ", want)
			}
			if turn%2 == 0 && turns > 0 {
				if d, e = far(m, turns+2, turn/2); label == "done" {
					d = farthest(&limbs, m, int64(s.mostD()), int64(s.least), 64, turn/2)
				}
				setLane(laneD, d)
				setLane(laneE, e)
			}
			d, e, before = lane(laneD), lane(laneE), words
			if label == "pass" {
				limbs.f, limbs.g = times(words.f, sign), times(words.g, sign)
				words.steps(s.count[0] + s.count[1])
				turns, sign = turns+1, -sign
			}
		})
		if turns+2 > s.mostD() || !ends(c, &limbs, d, 64, m) {
			t.Fatal("the end", turns, x, m)
		}
	})
}

// divide makes a start of 64 times the dividend, below 2p, and the forms in 256 bits go on from there (tests in C run
// invertpair and pair8). Half-way, d and e of both inversions are put at their bounds.
func TestDivide(t *testing.T) {
	for _, curve := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
		p, n, size := curve.Params().P, curve.Params().N, curve.Params().BitSize
		c := newX86(func(f *file) { invert52(f); reduce(f); divide(f, p) }, fmt.Sprint("ifma", size, "divide"))
		random, s, traces := rand.New(rand.NewSource(2)), numbers52, map[uint64]bool{}
		for i := range 60 {
			a, k, scale := new(big.Int).Rand(random, p), new(big.Int).Rand(random, n), new(big.Int).Rand(random, n)
			w := new(big.Int).Lsh(big.NewInt(int64(i+1)), uint(size-6))
			w = []*big.Int{w, new(big.Int).Sub(w, big.NewInt(1)), new(big.Int).Sub(p, big.NewInt(int64(i))), big.NewInt(int64(i - 3))}[i%4]
			if edge := i / 8; edge < 3 {
				a, k = big.NewInt(int64(edge-1)), big.NewInt(int64(1-edge))
				a.Mod(a, p)
				k.Mod(k, n)
			}
			callInvert(c, a, p, p, false)
			at := func(name string) int { return atR14 + slot*layout(name) }
			for m, to := range map[*big.Int]int{p: at("P"), n: at("N"), w: at("T0"), k: at("T1")} {
				cut(m, 9, 64, func(i int, x uint64) { c.put(to+8*i, x) })
			}
			for m, to := range map[*big.Int]int{p: at("P"), n: at("N")} {
				c.put(to+72, -new(big.Int).ModInverse(m, new(big.Int).Lsh(big.NewInt(1), 64)).Uint64())
			}
			start := new(big.Int).Mod(times(scale, 64), n)
			cut(start, 9, 60, func(i int, x uint64) { c.put(at("N")+8*layout("START")+8*i, x) })
			pair := i / 4 % 2
			c.reg["BX"], c.reg["DX"], c.reg["DI"], c.reg["K0"] = uint64(pair), uint64(at("T0")), uint64(at("WORK")), uint64(layout("SPACED"))
			turns, moved := 0, [2]*big.Int{w, scale}
			if a.Sign() == 0 { // gives 0
				a, k, moved = big.NewInt(1), big.NewInt(1), [2]*big.Int{a, k}
			}
			c.trace = 0
			c.run(func(label string) {
				if !strings.HasSuffix(label, "_pass") {
					return
				}
				defer func(trace uint64) { c.trace = trace }(c.trace)
				if e := join(9, 60, func(i int) uint64 { return c.at(c.address(scratch(startAt + i))) }); e.Cmp(times(p, 2)) >= 0 || e.Sub(e, times(w, 64)).Mod(e, p).Sign() != 0 {
					t.Fatal("the start", w)
				}
				if turns++; turns != 9 || pair == 0 || moved[1].Sign() == 0 {
					return
				}
				for l, m := range []*big.Int{p, p, n, n} { // by a multiple of m
					place := func(j int) int { return c.address(limbOfD(j)) + 8*l }
					top := size / 52
					x := join(top+1, 52, func(j int) uint64 { return c.at(place(j)) - bias51*bit(j == top) })
					x.Mod(x, m).Add(x, times(m, []int64{9, -10}[(i/8+l)%2]))
					cut(x, top+1, 52, func(j int, x uint64) { c.put(place(j), x+bias51*bit(j == top)) })
				}
			})
			if traces[c.trace] = true; len(traces) > 2 { // one for DIVIDE, one for PAIR
				t.Fatal("the path depends on the numbers")
			}
			for q, m := range []*big.Int{p, n}[:1+pair] {
				z := join(18, 32, func(i int) uint64 { return uint64(uint32(c.at(at("WORK") + q*slot + 4*i))) })
				if z.Cmp(m) >= 0 || z.Mul(z, []*big.Int{a, k}[q]).Sub(z, moved[q]).Mod(z, m).Sign() != 0 || turns != s.updates(passes(size))-pair {
					t.Fatal(size, q, i)
				}
			}
		}
	}
}

// Numbers that do not fit stop the generator.
func TestInversionsRefuse(t *testing.T) {
	kept30, kept52, counts, limbs := invert30, numbers52, passes, limbsFor
	with := func(size, n int) { // another count of passes for one size
		passes = func(bits int) int { return map[bool]int{true: n, false: counts(bits)}[bits == size] }
	}
	const least, most = 1<<61 + 1<<34, 1<<64 - 1<<61 - 1<<34 - 3<<59 - 1<<30 // of the raise
	for _, c := range []struct {
		why    string
		change func()
	}{
		{"too few groups", func() { invert30.round = 4 }},
		{"too few groups", func() { invert30.round = 3; with(384, 13) }},
		{"<nil>", func() { invert30.round = 5 }},
		{"three steps", func() { invert30.steps = 28 }},
		{"the marker", func() { invert30.marker = 61 }},
		{"the marker", func() { invert30.marker = 63 }},
		{"1/f", func() { invert30.newton = 2 }},
		{"the last update", func() { invert30.least = 47<<23 - 1 }},
		{"<nil>", func() { invert30.least = 47 << 23 }},
		{"<nil>", func() { invert30.least = 81 << 23 }},
		{"the last update", func() { invert30.least = 81<<23 + 1 }},
		{"the last update", func() { invert30.round = 7 + 4*18 }},
		{"the last update", func() { invert30.round = 1<<22 - 185 }}, // mostD has 20 bits
		{"the top limb", func() { invert30.round = 1<<22 - 184 }},
		{"the raise", func() { invert30.raise = least - 1<<30 }},
		{"<nil>", func() { invert30.raise = least }},
		{"<nil>", func() { invert30.raise = most }},
		{"the raise", func() { invert30.raise = 1<<62 + 1 }},
		{"the raise", func() { invert30.raise = most + 1<<30 }},
		{"a pass", func() { numbers52.count = [2]int{27, 24} }},
		{"a pass", func() { numbers52.count = [2]int{27, 26} }},
		{"too few passes", func() { numbers52.third = 1 << 17 / 3 }},
		{"too few passes", func() { with(384, 14) }},
		{"too few passes", func() { with(521, 19) }},
		{"the marker", func() { numbers52.marker = 58 }},
		{"<nil>", func() { numbers52.marker, numbers52.cut, numbers52.least = 61, 34, 30 }},
		{"<nil>", func() { numbers52.cut, numbers52.least = 93, 34 }},
		{"the marker", func() { numbers52.marker = 62 }},
		{"the counter", func() { numbers52.cut = 33 }},
		{"the counter", func() { numbers52.cut = 94 }},
		{"a top limb", func() { limbsFor = func(size int) int { return size / 52 } }},
		{"join", func() { numbers52.least = 29 }},
		{"join", func() { numbers52.least = 35 }},
	} {
		func() {
			defer func() {
				invert30, numbers52, passes, limbsFor = kept30, kept52, counts, limbs
				if why := fmt.Sprint(recover()); !strings.Contains(why, c.why) {
					t.Error(c.why, ": ", why)
				}
			}()
			c.change()
			invert(x86File())
			invert52(x86File())
		}()
	}
	refuses(t, "the falls", func() { numbers52.check(0) })
	if passes(384) != 15 || passes(521) != 20 {
		t.Error("passes")
	}
}

// The run stops at what it does not know.
func TestRunRefuses(t *testing.T) {
	for _, write := range []func(f *file){
		func(f *file) { f.JLE(f.to("x")) },
		func(f *file) { f.JLE(unitAt("reduce")) },
		func(f *file) { f.CMOVQLE(RAX, RBX) },
	} {
		c := newX86(func(f *file) { f.begin("u"); write(f) })
		refuses(t, "not run", func() { c.run(nil) })
	}
}

// A value has to be made before it is read, and lines that touch the same register or word keep their order.
func TestWeave52(t *testing.T) {
	v := &inversion{file: ifmaFile(), rest: RAX, size: 4}
	for makes, list := range map[bool][]func(x Op){
		true: {
			func(x Op) { v.VPADDQ(Y0, Y1, x) },
			func(x Op) { v.VPXORQ(x, x, x) },
			func(x Op) { v.VPSRLQ_Z(imm8(1), Y0, K1, x) },
		},
		false: {
			func(x Op) { v.VPADDQ(x, Y0, Y0) },
			func(x Op) { v.VPADDQ(Y0, x, x) },
			func(x Op) { v.VPSUBQ(x, x, x) },
			func(x Op) { v.VPXORQ(Y0, x, x) },
			func(x Op) { v.VPXORQ(x, x, K1, x) },
			func(x Op) { v.VPSUBQ(Y0, Y1, K1, x) },
			func(x Op) { v.VPMADD52LUQ(Y0, Y1, x) },
			func(x Op) { v.VPERMT2Q(Y0, Y1, x) },
			func(x Op) { v.VPTERNLOGQ_BCST(imm8(1), ptr(RSI), Y0, x) },
		},
	} {
		for _, write := range list {
			write(v.YMM())
			if lines := v.lines(); makes {
				v.allocate(lines)
			} else {
				refuses(t, "before it is written", func() { v.allocate(lines) })
			}
		}
	}
	v.VPXORQ(X0, X0, v.XMM())
	refuses(t, "another width", func() { v.allocate(v.lines()) })
	for clash, list := range map[bool][]func(){
		true: {
			func() { v.MOVQ(R8, R9); v.MOVL(R9L, R10L) },
			func() { v.MOVQ(R8, R9); v.MOVQ(R10, R8) },
			func() { v.MOVQ(R8, R9); v.MOVQ(R10, R9) },
			func() { v.MOVQ(R8, lastA); v.VPBROADCASTQ(lastA, Y0) },
			func() { v.MOVQ(R8, R9); v.MOVQ(R10, ptr(R9)) },
			func() { v.other("LEAL", Mem{Index: R8, Scale: 4}, R9L); v.MOVQ(R9, R10) },
			func() { v.MOVQ(R10, R8); v.other("LEAL", Mem{Index: R8, Scale: 4}, R9L) },
			func() { v.MOVQ(R8, RDX); v.MULXQ(R9, R10, R11) },
			func() { v.VPMOVQ2M(Y0, K1); v.VPSUBQ(Y1, Y1, K1, Y2) },
		},
		false: {func() { v.MOVQ(R8, R9); v.MOVQ(R8, R10) }, func() { v.MOVQ(R8, lastA); v.MOVQ(R9, lastH) }},
	} {
		for _, write := range list {
			write()
			l := v.lines()
			if sameOrder(l, l); clash {
				refuses(t, "out of order", func() { sameOrder(l, []*line{l[1], l[0]}) })
			} else {
				sameOrder(l, []*line{l[1], l[0]})
			}
			refuses(t, "lost or doubled", func() { sameOrder(l, []*line{l[0], l[0]}) })
			refuses(t, "lost or doubled", func() { sameOrder(l, []*line{l[0], l[1], l[1]}) })
		}
	}
}
