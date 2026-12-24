package main

import (
	"math/big"
	"testing"
)

// wideGives says whether the lanes' points, taken off their scale, add up to [k]G.
func wideGives(c combShape, k *big.Int) bool {
	lanes = 8
	defer func() { lanes = 4 }()
	m, x, n, F, FF := combWide()
	value, p, num := c.onNumbers(m.order(x, n, F, FF), k), c.prime, big.NewInt
	over := new(big.Int).ModInverse(value[F][0], p)
	if over == nil || new(big.Int).Exp(value[F][3], num(2), p).Cmp(value[FF][7]) != 0 {
		return false
	}
	sx, sy := num(0), num(0)
	for l := 7; l >= 0; l-- {
		a, b := new(big.Int).Exp(over, num(2), p), new(big.Int).Exp(over, num(3), p)
		a.Mod(a.Mul(a, value[x][l]), p)
		b.Mul(b, value[n][l]).Mul(b, new(big.Int).Rsh(new(big.Int).Add(p, num(1)), 1)).Mod(b, p)
		if !c.curve.IsOnCurve(a, b) {
			return false
		}
		sx, sy = c.curve.Double(sx, sy)
		sx, sy = c.curve.Add(sx, sy, a, b)
	}
	wx, wy := c.curve.ScalarBaseMult(k.Bytes())
	return sx.Cmp(wx) == 0 && sy.Cmp(wy) == 0
}

func TestCombWide(t *testing.T) {
	n, num := shapeWide.group, big.NewInt
	for i := range int64(9) {
		for _, k := range []*big.Int{num(i + 1), new(big.Int).Sub(n, num(i+1)), new(big.Int).Lsh(num(1), uint(64*i+8)), new(big.Int).Rand(noise, n)} {
			if !wideGives(*shapeWide, k) {
				t.Errorf("not [%x]G", k)
			}
		}
	}
	wrong := *shapeWide
	wrong.turned = func(leaf, _ int) bool { return leaf == 8 }
	if wideGives(wrong, num(5)) {
		t.Error("a wrong sign passes")
	}
	var lane []int
	for u := range 66 {
		lane = append(lane, 8*u)
	}
	near := new(big.Int).Lsh(num(1), 521) // R − T can be 2^521
	refuses(t, "R can be T", func() { steps8(lane, near) })
	near.Rsh(near, 1) // and 2R + T this
	for _, at := range lane[:65] {
		near.Add(near, new(big.Int).Lsh(num(127), uint(at)))
	}
	refuses(t, "2R + T can be zero", func() { steps8(lane, near) })
	refuses(t, "the top tooth", func() { steps8(lane[:65], n) })
}

// The end gives X/Z and Y/Z of the point that STEP leaves. tests/routine_test.c runs the text.
func TestWideEnd(t *testing.T) {
	lanes = 8
	defer func() { lanes = 4 }()
	m := &program{laneField: wide521}
	p, value := m.prime, map[*waiting][4]*big.Int{}
	given := func() sum {
		x := m.given(0, m.fresh)
		value[x[0].waiting] = [4]*big.Int{new(big.Int).Rand(noise, p), new(big.Int).Rand(noise, p), new(big.Int).Rand(noise, p), new(big.Int).Rand(noise, p)}
		return x
	}
	S, n, F, FF := given(), given(), given(), given()
	s, f := value[S[0].waiting], value[F[0].waiting][0]
	value[FF[0].waiting][1].Mul(f, f)
	result := wideEnd(m, S, n, F, FF)
	for _, step := range m.order(result) {
		for i, out := range step.out {
			value[out] = step.value(i, func(x *waiting, l int64) *big.Int { return value[x][l] })
		}
	}
	product := func(x ...*big.Int) *big.Int {
		r := big.NewInt(1)
		for _, y := range x {
			r.Mod(r.Mul(r, y), p)
		}
		return r
	}
	r, N := value[result], new(big.Int).Sub(s[3], product(value[n[0].waiting][0], s[1]))
	if product(r[0], s[0], f, f).Cmp(product(s[2], r[2])) != 0 || product(r[1], big.NewInt(2), s[1], f, f, f).Cmp(product(N, r[2])) != 0 {
		t.Error("another point")
	}
}
