package main

import (
	"crypto/elliptic"
	"math/big"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

func TestTimes384Refuses(t *testing.T) {
	refuses(t, "the last addition", func() { noStepFails384(new(big.Int).Add(special384, big.NewInt(2))) })
	refuses(t, "a step can fail", func() {
		n := lanes384.group
		defer func() { lanes384.group = n }()
		lanes384.group = new(big.Int).SetBit(big.NewInt(1), 96, 1)
		noStepFails384(n)
	})
	wide := func(i int, more int64) func() { // a factor beyond the range of the state
		return func() {
			g, s := line384{&rows{graph: newGraph()}}, lineSpan(i)
			a := g.get(R9, i, span{s.lo - more, s.hi})
			g.put(lineZ, g.sum(halfRows{}, term384{a, g.moved(a), g.known(lineZ)}))
		}
	}
	refuses(t, "<nil>", wide(lineN, 0))
	refuses(t, "may be negative", wide(lineN, rowLift))
	refuses(t, "not within", func() { g := (line384{&rows{graph: newGraph()}}); g.put(lineN, g.get(R9, lineX, lineSpan(lineX))) })
}

// TestColumns384 runs the programs on numbers. The scale is a product of all denominators, so it is zero if a step fails.
func TestColumns384(t *testing.T) {
	curve, num := elliptic.P384(), big.NewInt
	n := curve.Params().N
	mod := func(x *big.Int) *big.Int { return x.Mod(x, p384) }
	mul := func(x ...*big.Int) *big.Int {
		r := num(1)
		for _, y := range x {
			mod(r.Mul(r, y))
		}
		return r
	}
	sub := func(a, b *big.Int) *big.Int { return mod(new(big.Int).Sub(a, b)) }
	entry := &program{laneField: lanes384}
	point := entry.given(0, func(int) span { return span{0, 2<<48 - 2} })
	first := entry.intoPlane(point)[0].waiting
	m, states, columns, Z, u := lanes384Times()
	steps := m.order(append(columns, u)...)
	scalars := []*big.Int{special384, new(big.Int).Rsh(n, 1), new(big.Int).Rand(noise, n)}
	for i := range int64(6) {
		scalars = append(scalars, num(2*i+1), new(big.Int).Sub(n, num(2*i+2)), new(big.Int).Lsh(num(1), uint(64*i+8)))
	}
	for _, k := range scalars {
		k = new(big.Int).SetBit(k, 0, 1)
		value := map[*waiting][4]*big.Int{}
		var column [][2]*big.Int
		signs := new(big.Int).SetBit(k, 384, 1)
		run := func(steps []*laneStep) {
			for _, s := range steps {
				if s.kind == "turn" && len(s.in) == 4 {
					continue
				} else if s.kind == "turn" {
					v := 5 - (s.out[0].place-columnsAt384)/512
					for l := range 4 {
						column[4*v+l] = [2]*big.Int{value[s.in[0]][l], value[s.in[1]][l]}
					}
					continue
				}
				for i, out := range s.out {
					if s.kind != "look" {
						value[out] = s.value(i, func(x *waiting, l int64) *big.Int { return value[x][l] })
						continue
					}
					var v [4]*big.Int
					for l := range v {
						c, at := oneIf(s.in[0].place >= tablesAt384+512), s.forms
						v[l] = num(0)
						for j := range 2 {
							d := 2*int(bitsOf(signs, 96*(2*at[1]+j)+16*at[0]+4*l+1, 4)) - 15
							row := max(d, -d) / 2
							e := new(big.Int).Set(value[s.in[row/4].by.in[row%4]][2*at[1]+j])
							if c == 1 && (d < 0) != turned384(4*at[0]+l) {
								e.Neg(e)
							}
							if i == 0 && j == 0 {
								e.Neg(e)
							}
							mod(v[l].Add(v[l], e))
						}
					}
					value[out] = v
				}
			}
		}
		px, py := curve.ScalarBaseMult([]byte{77})
		z := new(big.Int).Rand(noise, p384)
		n2 := mul(py, z, z, z, num(2))
		value[point[0].waiting] = [4]*big.Int{mul(px, z, z), n2, z, n2}
		run(entry.order(first))
		a := value[first] // s, eta, t, H
		var lanes [12][4]*big.Int
		for i := range 291 {
			if i%96 < 3 {
				for l := range a {
					lanes[4*(i%96)+l][i/96] = a[l]
				}
			}
			w := sub(a[3], a[0])
			e := sub(w, a[2])
			G := mul(e, a[0])
			F := sub(G, mul(w, w))
			a = [4]*big.Int{mul(G, e, e), mul(F, a[1]), mul(F, F), mul(F, a[2], a[2])}
		}
		for i, w := range states {
			value[w] = lanes[i]
		}
		column = make([][2]*big.Int, 24)
		run(steps)
		over := new(big.Int).ModInverse(value[Z][0], p384)
		if over == nil || value[Z][0].Cmp(value[Z][3]) != 0 || value[u][0].Cmp(mul(value[Z][0], value[Z][0])) != 0 {
			t.Fatalf("a step fails for %x", k)
		}
		half := new(big.Int).ModInverse(num(2), p384)
		var sx, sy *big.Int
		for c := 23; c >= 0; c-- { // −(16S + T)
			x, y := mul(column[c][0], over, over), mul(column[c][1], over, over, over, half)
			if c < 23 {
				sx, sy = curve.ScalarMult(sx, sy, []byte{16})
				if equal := sx.Cmp(x) == 0; equal != (c == 0 && k.Cmp(special384) == 0) {
					t.Errorf("an addition fails for %x", k)
				}
				x, y = curve.Add(sx, sy, x, y)
				y.Sub(p384, y)
			}
			sx, sy = x, y
		}
		if wx, wy := curve.ScalarMult(px, py, k.Bytes()); sx.Cmp(wx) != 0 || sy.Cmp(wy) != 0 {
			t.Errorf("not [%x]P", k)
		}
	}
}
