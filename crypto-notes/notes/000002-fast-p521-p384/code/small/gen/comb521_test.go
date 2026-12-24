package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"testing"
)

// TestLanesComb521 runs the program of the comb on numbers. The scale is a product of all denominators, so it is zero if a
// step fails.
func TestLanesComb521(t *testing.T) {
	curve := elliptic.P521()
	n, p, num := curve.Params().N, curve.Params().P, big.NewInt
	m, x, y, F := lanesComb521()
	steps := m.order(x, y, F)
	checkSteps(t, steps)
	scalars := []*big.Int{new(big.Int).Rand(noise, n), new(big.Int).Rsh(n, 1)}
	for i := range int64(9) {
		scalars = append(scalars, num(i+1), new(big.Int).Sub(n, num(i+1)), new(big.Int).Lsh(num(1), uint(64*i+8)))
	}
	for _, k := range scalars {
		value := shape521.onNumbers(steps, k)
		over := new(big.Int).ModInverse(new(big.Int).Lsh(value[F][0], 3), p)
		if over == nil {
			t.Fatalf("a step fails for %x", k)
		}
		sx, sy := num(0), num(0)
		for l := 3; l >= 0; l-- { // −8S + T
			a, b := new(big.Int).Exp(over, num(2), p), new(big.Int).Exp(over, num(3), p)
			a.Mod(a.Mul(a, value[x][l]), p)
			b.Mul(b, value[y][l]).Mul(b, new(big.Int).Rsh(new(big.Int).Add(p, num(1)), 1)).Mod(b, p)
			if l < 3 {
				sx, sy = curve.ScalarMult(sx, sy, []byte{8})
				sy.Sub(p, sy)
			}
			sx, sy = curve.Add(sx, sy, a, b)
		}
		if wx, wy := curve.ScalarBaseMult(k.Bytes()); sx.Cmp(wx) != 0 || sy.Cmp(wy) != 0 {
			t.Errorf("not [%x]G", k)
		}
	}
}

var shapeRows = map[string][32][2]*big.Int{}

// onNumbers has the values of all steps.
func (c *combShape) onNumbers(steps []*laneStep, k *big.Int) map[*waiting][]*big.Int {
	n, p, num := c.group, c.prime, big.NewInt
	tables := func(set int) [32][2]*big.Int {
		name := fmt.Sprint(c.table(), set)
		if shapeRows[name][0][0] == nil {
			shapeRows[name] = c.rows(set)
		}
		return shapeRows[name]
	}
	signs := new(big.Int).Lsh(num(1), uint(c.signs))
	signs.Sub(signs, n).Rsh(signs, 1).Add(signs, k)
	value := map[*waiting][]*big.Int{}
	for _, s := range steps {
		for i, out := range s.out {
			v := make([]*big.Int, c.lanes())
			for l := range v {
				switch v[l] = num(0); s.kind {
				case "look":
					part, leaves := s.part, s.leaves
					entry := func(leaf int) *big.Int {
						places, row := c.teeth(leaf, l)
						top := signs.Bit(places[len(places)-1])
						for j, at := range places[:len(places)-1] {
							row += oneIf(signs.Bit(at) == top) << j
						}
						e := new(big.Int).Set(tables(c.set(leaf))[row][part])
						if part == 1 && (top == 0) != c.turned(leaf, l) {
							e.Neg(e)
						}
						return e
					}
					if !c.pairs {
						v[l] = entry(leaves[i])
					} else {
						v[l].Mul(entry(leaves[i/2]), num(int64(2*(i%2)-1))).Add(v[l], entry(leaves[2+i/2]))
					}
				default:
					v[l] = s.value(i, func(x *waiting, from int64) *big.Int { return value[x][from^int64(l&4)] })[l%4]
				}
				v[l].Mod(v[l], p)
			}
			value[out] = v
		}
	}
	return value
}
