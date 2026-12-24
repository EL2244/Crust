package main

import (
	"crypto/elliptic"
	"fmt"
	"math"
	"math/big"
	"slices"
	"testing"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// fpTextOf gives the text of a leaf to run. It takes the limbs a at SI and b at DX in the lane given; the other lanes have zeros.
func fpTextOf(name string, g *fpGraph) func(a, b [8]float64, lane int) [8]float64 {
	c := newX86(func(f *file) {
		f.begin(name, "")
		f.timed(name, []int{}, func() { g.emit(f) })
		f.RET()
		fpData(f)
	})
	return func(a, b [8]float64, lane int) (out [8]float64) {
		clear(c.mem[:512])
		for i := range 8 {
			c.put(32*i+8*lane, math.Float64bits(a[i]))
			c.put(256+32*i+8*lane, math.Float64bits(b[i]))
		}
		c.reg["SI"], c.reg["DX"], c.reg["DI"], c.reg["BX"] = 128, 256+128, 512+128, 1024+128
		c.run(func(string) {})
		for i := range out {
			out[i] = math.Float64frombits(c.at(512 + 32*i + 8*lane))
		}
		return out
	}
}

func fpResidue(limbs [8]float64) *big.Int {
	x := new(big.Int)
	for i := 7; i >= 0; i-- {
		x.Lsh(x, 48).Add(x, big.NewInt(int64(limbs[i])))
	}
	return x.Mod(x, p384)
}

// TestLeaves runs product and carry on limbs at the ends of their ranges, with many patterns of signs, and between them.
func TestLeaves(t *testing.T) {
	product, carry := fpTextOf("open384mul", fpProduct()), fpTextOf("open384carry", fpCarry())
	for i := 0; i < 3<<16; i += 37 {
		var a, b, c [8]float64
		most := []float64{fpFactor, math.Floor(math.Sqrt(fpRoom)), fpUnit}[i>>16]
		for j := range a {
			scale := []float64{1, 1, noise.Float64()}[noise.Intn(3)]
			a[j] = math.Floor(scale*most) * float64(i>>j&1*2-1)
			b[j] = math.Floor(math.Floor(fpRoom/most)*scale) * float64(i>>(8+j)&1*2-1)
			b[j] = max(-fpFactor, min(b[j], fpFactor))
			c[j] = math.Floor(scale*(0x1p53-1)) * float64(i>>j&1*2-1)
		}
		ab, want := product(a, b, i&3), new(big.Int).Mul(fpResidue(a), fpResidue(b))
		if fpResidue(ab).Cmp(want.Mod(want, p384)) != 0 || fpResidue(carry(c, c, i&3)).Cmp(fpResidue(c)) != 0 {
			t.Fatal("a wrong residue", a, b, c)
		}
		for j, x := range carry(c, c, i&3) {
			if max(math.Abs(x), math.Abs(ab[j])) > fpUnit {
				t.Fatal("out of range", a, b, c)
			}
		}
	}
}

func TestDoublesRefuse(t *testing.T) {
	limb := func(g *fpGraph, name string, most float64) *fpValue { return g.limb(name, ptr(RSI), most) }
	refuses(t, "inexact", func() { g := newFPGraph(); g.plus(limb(g, "a", 0x1p52), limb(g, "b", 0x1p52)) })
	refuses(t, "binade", func() {
		g := newFPGraph()
		g.unknown("ab", rat(-0x1p102), rat(0x1p102))
		g.split(limb(g, "a", 1), limb(g, "b", 1))
	})
	refuses(t, "no bound", func() { g := newFPGraph(); g.split(limb(g, "a", 1), limb(g, "b", 1)) })
	refuses(t, "binade", func() { g := newFPGraph(); g.pattern(limb(g, "a", 1), 52) })
	refuses(t, "binade", func() { g := newFPGraph(); g.real(g.up(g.word(1), 1), 52) })
	refuses(t, "a double for a word", func() { g := newFPGraph(); g.up(limb(g, "a", 1), 1) })
	refuses(t, "a word for a double", func() { g := newFPGraph(); g.plus(g.word(1), g.word(1)) })
	refuses(t, "wrap", func() {
		g := newFPGraph()
		_, high := g.cut(g.word(1), 16)
		g.cut(high, 1)
	})
	refuses(t, "a limb of a result", func() { g := newFPGraph(); g.store(0, limb(g, "a", fpUnit)) })
	refuses(t, "a wrong factor", func() {
		g := newFPGraph()
		a := limb(g, "a", 1)
		g.store(0, a)
		g.gives(a.is.by(rat(2)))
	})
	refuses(t, "no integer", func() { g := newFPGraph(); g.store(0, g.plus(limb(g, "a", 1), g.number(0.5))) })
	refuses(t, "not an integer", func() { g := newFPGraph(); g.rounded("VADDPD", nil, 100, g.number(0.5), g.number(1)) })
	for why, wrong := range map[string]func(m *fpPlan, one fpQuad){
		"do not hold":   func(m *fpPlan, one fpQuad) { m.hold(one.by(64)) },
		"no integer":    func(m *fpPlan, one fpQuad) { m.hold(fpQuad{{{one[0][0].fpHeld, 0, 0.5}}}) },
		"does not fit":  func(m *fpPlan, one fpQuad) { m.put(one.by(3), m.placed(fpScale)) },
		"fit its place": func(m *fpPlan, one fpQuad) { m.mulTo(one, one, m.placed(fpState)) },
		"overwritten":   func(m *fpPlan, one fpQuad) { m.mulTo(one.by(2), one.by(2), m.placed(fpState)); m.sqr(one) },
		"read after":    func(m *fpPlan, one fpQuad) { m.mulTo(one.by(2), one.by(2), m.placed(fpState)); m.hold(one.by(2)) },
		"after it was": func(m *fpPlan, one fpQuad) {
			m.mulTo(m.carry(one, nil).lanes(), one.by(2), m.placed(fpState))
			m.carry(one, nil)
		},
		"outside the frame": func(m *fpPlan, one fpQuad) { m.placed(fpPlaces) },
		"a factor out of range": func(m *fpPlan, one fpQuad) { // the carry for lane 1 raises lane 0
			m.mul(fpQuad{m.unity(), one[1].by(20)}, fpQuad{one[0].by(15).and(m.unity().by(0x1.4p46)), one[1]})
		},
		"nothing reads": func(m *fpPlan, one fpQuad) { m.sqr(one); m.emit(x86File(), false) },
	} {
		refuses(t, why, func() { m := new(fpPlan); wrong(m, m.placed(fpState).lanes()) })
	}
}

// TestRounded holds the error and the grid to a sum that lies half way, and keeps a sum that is read again.
func TestRounded(t *testing.T) {
	g := newFPGraph()
	a, big := g.limb("a0", byteAt(-128, RSI), 0x1p47), g.number(0x1.8p100)
	r := g.rounded("VADDPD", a.is.and(twoTo(0), big.is), 100, a, big)
	if lo, hi := g.span(r.is.and(rat(-1), a.is).and(rat(-1), big.is)); lo.Cmp(rat(-0x1p47)) != 0 || hi.Cmp(rat(0x1p47)) != 0 || r.grid != 48 {
		t.Error("error or grid")
	}
	g = newFPGraph()
	a = g.limb("a0", byteAt(-128, RSI), 8)
	s := g.plus(a, a)
	g.store(0, g.exactly("VFMADD231PD", s.is.and(rat(3), a.is), g.number(3), a, s))
	g.store(1, s)
	if out := fpTextOf("open384test", g)([8]float64{1}, [8]float64{}, 0); out[0] != 5 || out[1] != 2 {
		t.Error("a sum is lost")
	}
}

// TestSpills needs more registers than there are, where an operand from a spill is read for the last time.
func TestSpills(t *testing.T) {
	g := newFPGraph()
	var x []*fpValue
	for i := range 40 {
		x = append(x, g.plus(g.limb(fmt.Sprint("a", i%8), byteAt(32*(i%8)-128, RSI), 64), g.number(float64(i))))
	}
	for i := range 8 {
		g.store(i, g.minus(g.plus(g.plus(x[i], x[8+i]), g.plus(x[16+i], x[39-i])), x[24+i]))
	}
	a := [8]float64{3, 5, 7, 11, 13, 17, 19, 23}
	for i, s := range fpTextOf("open384test", g)(a, a, 0) {
		if s != 2*a[i]+a[7-i]+float64(39+i) {
			t.Error("limb", i, s)
		}
	}
}

// A frame has the residues at their addresses, counted from BX, and the value of BP.
type fpFrameOf struct {
	at map[int]*big.Int
	bp int
}

func (fr *fpFrameOf) address(m Mem, lane int) int {
	return m.Disp + 8*lane + map[Register]int{RBP: fr.bp}[m.Base]
}

// run takes the steps as emit places them. What no step has written is no number, and stops the test.
func (fr *fpFrameOf) run(m fpPlan, times int) {
	for _, s := range slices.Repeat(m.steps, times) {
		for _, h := range s.in {
			if d := fr.address(h.at, 0) - fr.address(s.out.at, 0); -fpBytes < d && d < fpBytes {
				panic("a result on its operand")
			}
		}
		var out [4]*big.Int
		for l := range out {
			in := func(k int) *big.Int { return fr.at[fr.address(s.in[k].at, l)] }
			switch out[l] = new(big.Int); s.kind {
			case "mul":
				out[l].Mul(in(0), in(1))
			case "carry":
				out[l].Set(in(0))
			}
			for _, t := range s.terms {
				out[l].Add(out[l], new(big.Int).Mul(big.NewInt(int64(t.times[l])), fr.at[fr.address(t.at, t.from[l])]))
			}
		}
		for l, x := range out {
			fr.at[fr.address(s.out.at, l)] = x.Mod(x, p384)
		}
	}
}

func (f *file) named(unit string) *file { f.unit = unit; return f }

func (fr *fpFrameOf) set(place, lane int, x *big.Int) { fr.at[fpPlace(place).Disp+8*lane] = x }
func (fr *fpFrameOf) get(place, lane int) *big.Int    { return fr.at[fpPlace(place).Disp+8*lane] }

// look stores an entry by a digit, as pick does.
func (fr *fpFrameOf) look(place, lane, digit, bits int, entry func(int) (x, y *big.Int)) {
	minus := digit>>(bits-1) - 1
	x, y := entry((digit ^ minus) & (1<<(bits-1) - 1))
	fr.set(place, lane, x)
	fr.set(place+1, lane, new(big.Int).Mul(y, big.NewInt(int64(2*minus+1))))
}

var placedPlans = map[string]fpPlan{}

// fpMultiply is [k]P, or [k]G if x is nil. change may spoil plan number which.
func fpMultiply(k, x, y *big.Int, which int, change func(*fpPlan)) (rx, ry *big.Int) {
	fr, n, count, top := &fpFrameOf{at: map[int]*big.Int{}}, elliptic.P384().Params().N, 0, 3
	run := func(plan func() fpPlan, times int) {
		m, found := placedPlans[fmt.Sprintf("%p", plan)]
		if !found || count == which {
			if m = plan(); count == which {
				change(&m)
			}
			m.emit(x86File().named("open384test"), false)
		}
		if count != which {
			placedPlans[fmt.Sprintf("%p", plan)] = m
		}
		fr.run(m, times)
		count++
	}
	for l := range 4 {
		fr.set(fpOne, l, big.NewInt(1))
		fr.set(fpScale, l, big.NewInt(1))
	}
	s := new(big.Int).Sub(twoTo(384).Num(), big.NewInt(1))
	if x == nil {
		s.Sub(s, n).Rsh(s, 1).Add(s, k)
		for i := range 64 {
			odd, t, l, digit := i/32, i/4%8, i%4, 0
			for u := range 6 {
				digit += int(s.Bit(8*(6*t+u)+2*l+odd)) << u
			}
			fr.look(fpLeaves+16*odd+2*t, l, digit, 6, func(e int) (x, y *big.Int) { return fpEntry(t, e) })
		}
		run(fpTree, 1)
	} else {
		if s.Add(s, k); k.Bit(0) == 0 {
			s.Sub(s, n)
		}
		s.Rsh(s, 1)
		for l := range 4 {
			fr.set(fpPoint, l, []*big.Int{x, y}[l%2])
		}
		fr.bp = fpPlace(fpColumns).Disp
		run(planeEntry, 1)
		for i := range 7 {
			for l := range 4 {
				fr.set(fpColumns+i+1, l, fr.get(fpColumns+i, l))
			}
			fr.bp += fpBytes
			run(planeDoubling, 48)
		}
		run(pairTables, 1)
		for four := range 6 {
			for i := range 16 {
				j, at := i/4, 96*(i/4)+8*four+2*(i%4)
				digit := int(s.Bit(at) + 2*s.Bit(at+1) + 4*s.Bit(at+48) + 8*s.Bit(at+49))
				fr.look(fpPicked+2*j, i%4, digit, 4, func(e int) (x, y *big.Int) { return fr.get(fpTable+2*e, j), fr.get(fpTable+2*e+1, j) })
			}
			fr.bp = fpPlace(fpColumns + 5*four).Disp
			run(columnSums, 1)
		}
		top = 23
	}
	for c := top; c >= 0; c-- {
		fr.bp = fpPlace(fpColumns+5*(c/4)).Disp + 8*(c%4)
		run(map[bool]func() fpPlan{true: chainStart, false: chainStep}[c == top], 1)
	}
	run(chainEnd, 1)
	over := new(big.Int).ModInverse(fr.get(fpColumns, 2), p384)
	if over == nil {
		return big.NewInt(0), big.NewInt(0)
	}
	rx, ry = new(big.Int).Exp(over, big.NewInt(2), p384), new(big.Int).Exp(over, big.NewInt(3), p384)
	return rx.Mod(rx.Mul(rx, fr.get(fpColumns, 0)), p384), ry.Mod(ry.Mul(ry, fr.get(fpColumns, 1)), p384)
}

// TestOpen runs the plans on numbers. Z is a product of all denominators, so it is zero if a step fails. Then each factor
// of each sum is changed in turn, which must show.
func TestOpen(t *testing.T) {
	curve := elliptic.P384()
	n := curve.Params().N
	px, py := curve.ScalarBaseMult(new(big.Int).Rand(noise, n).Bytes())
	right := func(k *big.Int, base bool, which int, change func(*fpPlan)) bool {
		wx, wy := curve.ScalarMult(px, py, k.Bytes())
		x, y := px, py
		if base {
			wx, wy = curve.ScalarBaseMult(k.Bytes())
			x = nil
		}
		x, y = fpMultiply(k, x, y, which, change)
		return x.Cmp(wx) == 0 && y.Cmp(wy) == 0
	}
	for i := range int64(8) {
		for _, k := range []*big.Int{big.NewInt(i + 1), new(big.Int).Sub(n, big.NewInt(i+1)), twoTo(48*int(i) + 7).Num(), new(big.Int).Rand(noise, n)} {
			if !right(k, true, nothing, nil) || !right(k, false, nothing, nil) {
				t.Errorf("wrong for %x", k)
			}
		}
	}
	k := new(big.Int).Rand(noise, n)
	for _, c := range []struct {
		base  bool
		which int
		plan  fpPlan
	}{{true, 0, fpTree()}, {true, 1, chainStart()}, {true, 3, chainStep()}, {true, 5, chainEnd()}, {false, 0, planeEntry()},
		{false, 7, planeDoubling()}, {false, 8, pairTables()}, {false, 9, columnSums()}} {
		for i, s := range c.plan.steps {
			for j := range s.terms {
				free := c.which == 8 && len(s.terms) == 1 && s.terms[0].all(1) // factors of the common denominator
				if !free && right(k, c.base, c.which, func(m *fpPlan) {
					for l := range 4 {
						m.steps[i].terms[j].times[l]++
					}
				}) {
					t.Errorf("plan %d takes another factor in step %d: %v", c.which, i, s.terms[j].times)
				}
			}
		}
	}
}

func TestCentred(t *testing.T) {
	x, _ := fpEntry(7, 31)
	limbs := fpLimbs(x)
	for _, l := range limbs {
		if math.Abs(l) > 0x1p47 || fpResidue(limbs).Cmp(x) != 0 {
			t.Fatal("not centred")
		}
	}
}
