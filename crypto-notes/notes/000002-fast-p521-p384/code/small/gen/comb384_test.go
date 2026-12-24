package main

import (
	"math/big"
	"slices"
	"testing"
)

// TestLanesComb384 runs the program of the comb on numbers. Z is a product of all denominators, so it is zero if a step fails.
func TestLanesComb384(t *testing.T) {
	c := shape384
	n, p, num := c.group, c.prime, big.NewInt
	m, result := lanesComb384()
	steps := paths(m.order(result))
	checkSteps(t, steps)
	scalars := []*big.Int{new(big.Int).Rand(noise, n), new(big.Int).Rsh(n, 1)}
	for i := range int64(6) {
		scalars = append(scalars, num(i+1), new(big.Int).Sub(n, num(i+1)), new(big.Int).Lsh(num(1), uint(64*i+8)))
	}
	for _, k := range scalars {
		v := c.onNumbers(steps, k)[result]
		over := new(big.Int).ModInverse(v[2], p)
		if over == nil {
			t.Fatalf("a step fails for %x", k)
		}
		x, y := c.curve.ScalarBaseMult(k.Bytes())
		if x.Cmp(v[0].Mod(v[0].Mul(v[0], over), p)) != 0 || y.Cmp(v[1].Mod(v[1].Mul(v[1], over), p)) != 0 {
			t.Errorf("not [%x]G", k)
		}
	}
}

// A place is not taken while its element is still to be read, and a layout whose places repeat is refused.
func TestLanesComb384Refuses(t *testing.T) {
	m := &program{laneField: &laneField{ifmaField: ifma384, product: lanes384.product, write: lanes384.write, masks: lanes384.masks}}
	x := m.sqr(m.given(0, m.product))
	y := m.sqr(x)
	y[0].after = x[0].waiting
	f := x86File()
	f.forIFMA = true
	refuses(t, "too early", func() { m.run(f, m.order(m.mul(x, y)[0].waiting)) })
	teeth := shape384.teeth
	defer func() { shape384.teeth = teeth }()
	shape384.teeth = func(leaf, lane int) ([]int, int) { return teeth(leaf&^1, lane) }
	refuses(t, "a step can fail", func() { lanesComb384() })
	shape384.teeth = func(leaf, lane int) ([]int, int) { p, _ := teeth(leaf, lane); p[5] -= oneIf(leaf == 15); return p, 0 }
	if holds(func() { lanesComb384() }) {
		t.Error("places that do not tile pass")
	}
}

// The join fails for T = 2R, gives O for T = −4R, and is right for T = −2R; joins384 knows that.
func TestJoin384(t *testing.T) {
	c, num := shape384, big.NewInt
	for second, fails := range map[int64]bool{5: false, -2: false, 2: true, -4: true} {
		m := &program{laneField: lanes384}
		x, n, half := m.given(0, m.product), m.given(0, m.product), m.given(0, m.product)
		result := m.join384(pointPair{x: x, n: n}, half)
		value := map[*waiting][]*big.Int{half[0].waiting: slices.Repeat([]*big.Int{num(12345)}, 4)}
		scale := func(a *big.Int, by, power int64) *big.Int {
			return new(big.Int).Mul(a, new(big.Int).Mul(num(by), new(big.Int).Exp(num(2*12345), num(power), nil)))
		}
		for _, k := range []int64{7, 11, second, 1} {
			a, b := c.curve.ScalarBaseMult(new(big.Int).Mod(num(k), c.group).Bytes())
			value[x[0].waiting], value[n[0].waiting] = append(value[x[0].waiting], scale(a, 1, 2)), append(value[n[0].waiting], scale(b, 2, 3))
		}
		for _, s := range m.order(result) {
			for i, out := range s.out {
				v := s.value(i, func(x *waiting, l int64) *big.Int { return value[x][l] })
				value[out] = v[:]
			}
		}
		v := value[result]
		if (v[2].Sign() == 0) != fails {
			t.Fatal(second)
		}
		a, b := c.curve.ScalarBaseMult(new(big.Int).Mod(num(-64-16*second+4*11-7), c.group).Bytes())
		if !fails && (a.Mod(a.Mul(a, v[2]), c.prime).Cmp(v[0]) != 0 || b.Mod(b.Mul(b, v[2]), c.prime).Cmp(v[1]) != 0) {
			t.Error(second)
		}
	}
	refuses(t, "a step can fail", func() { joins384(signs{{0}, {0}, {1}, {0}}) })
	refuses(t, "a step can fail", func() { joins384(signs{{0}, {0}, {2}, {0}}) })
	refuses(t, "do not tile", func() { joins384(signs{{0}, {0}, {0}, {0}}) })
}

// carried384 is right at the ends of its range, and around 2^384.
func TestCarried384(t *testing.T) {
	for i := range 300 {
		g, known, want := newGraph(), map[*value]words4{}, new(big.Int)
		var c element
		for k := range 8 {
			w := []int64{0, 1<<48 - 1, 1 << 48, 1<<52 - 1, noise.Int63n(1 << 52)}[noise.Intn(5)]
			if i%2 == 0 && k > 1 { // so that the first fold carries out
				w = 1<<48 - 1 + int64(oneIf(k == 7))<<50
			}
			c = append(c, g.arrives(k, same(0, 1<<52-1)))
			known[c[k]] = all(w)
			want.Add(want, new(big.Int).Lsh(big.NewInt(w), uint(48*k)))
		}
		c = carried384(g, c)
		run(t, g, known)
		for k := range 8 {
			want.Sub(want, new(big.Int).Lsh(big.NewInt(known[c[k]][0]), uint(48*k)))
		}
		if want.Mod(want, p384).Sign() != 0 {
			t.Fatal("another residue")
		}
	}
}
