package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"math/big"
	"slices"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// TestPaired521 runs the program of the windows on numbers.
func TestPaired521(t *testing.T) {
	curve := elliptic.P521()
	n, p, num := curve.Params().N, curve.Params().P, big.NewInt
	mod := func(x *big.Int) *big.Int { return x.Mod(x, p) }
	times := func(a ...*big.Int) *big.Int {
		x := num(1)
		for _, y := range a {
			mod(x.Mul(x, y))
		}
		return x
	}
	multiple := func(e int64) (x, y *big.Int) { return curve.ScalarBaseMult(new(big.Int).Mod(num(e), n).Bytes()) }
	// The chain: (−2)^j·G at the scale Z[j], with Z[j + 1] = N[j]·Z[j].
	var early [11][3]*big.Int
	Z := new(big.Int).Rand(noise, p)
	for j := range early {
		x, y := multiple(1 << j * int64(1-j%2*2))
		early[j] = [3]*big.Int{times(x, Z, Z), times(y, num(2), Z, Z, Z), num(1)}
		for i := range j {
			early[i][earlyM] = times(early[i][earlyM], early[j-1][earlyN])
		}
		if j < 10 {
			Z = times(Z, early[j][earlyN])
		}
	}
	m, points, F := paired521()
	results := []*waiting{F[0].waiting}
	for _, p := range points {
		results = append(results, p.x[0].waiting, p.n[0].waiting)
	}
	F[0].readBy = never
	steps := m.order(results...)
	text := x86File()
	text.forIFMA = true
	m.run(text, steps)
	inPlace521(steps)
	checkSteps(t, steps)
	refuses(t, "the last addition", func() { noStepFails521(new(big.Int).Add(n, num(2))) }) // 3 modulo 4
	refuses(t, "a step can fail", func() { noStepFails521(new(big.Int).Rsh(n, 3).SetBit(new(big.Int).Rsh(n, 3), 0, 1)) })
	refuses(t, "a table has taken", func() { inPlace521(slices.Concat(steps, steps)) })
	// Every pair of digits meets every lane.
	for turn := range 20 {
		digit := func(row, l, i int) int64 { // h, as windowDigits cuts it
			if row == windowRows {
				return int64(15 + turn%2)
			}
			return int64((52*turn + 4*row + l) >> (5 * i) & 31)
		}
		value := map[int][4]*big.Int{} // by places, so that a value that is overwritten too soon shows
		tabled := false
		for _, s := range steps {
			var made [][4]*big.Int
			for i := range s.out {
				var v [4]*big.Int
				for l := range v {
					in := func(j int) *big.Int { return value[s.in[j].place][l] }
					var a [5]int
					kind, rest, _ := strings.Cut(s.kind, " ")
					fmt.Sscan(strings.Replace(rest, "[", " ", 1), &a[0], &a[1], &a[2], &a[3], &a[4])
					switch v[l] = num(0); kind {
					case "across":
						if tabled {
							t.Fatal("a table has taken the place of the first doublings")
						}
						v[l].Set(early[a[1+l]][a[0]])
					case "entries":
						for j := range 2 {
							d := 2*digit(a[1], l, j) - 31
							place := int(max(d, -d) / 2)
							place ^= 3 * (place >> 2 & 1)
							e := value[s.after[4*j+place/4].place][place%4]
							if a[0] == 1 && (d < 0) != (j == 1) {
								e = times(e, num(-1))
							}
							v[l].Add(v[l], times(e, num(int64(1-2*oneIf(i+j == 0)))))
						}
					case "sums":
						for _, a := range s.sums[i] {
							v[l].Add(v[l], times(num(a.times*int64(oneIf(has(a.mask, l)))), value[a.place][a.lanes[l]]))
						}
					case "sqr":
						v[l] = times(in(0), in(0))
					case "sqrless":
						v[l].Sub(times(in(0), in(0)), in(1))
					case "mulless":
						v[l].Sub(times(num(2), in(0), in(1)), in(2))
					default:
						for j := 0; j < len(s.in); j += 2 {
							v[l].Add(v[l], times(in(j), in(j+1)))
						}
					}
					mod(v[l])
				}
				made = append(made, v)
			}
			for i, out := range s.out {
				value[out.place] = made[i]
				tabled = tabled || oddTablesAt <= out.place && out.place < pointsAt
			}
		}
		scale := times(value[F[0].place][0], num(8), Z)
		for r, q := range points {
			for l := range 4 - 3*(r/windowRows) {
				e := -32*(2*digit(r, l, 1)-31) - (2*digit(r, l, 0) - 31)
				if r == windowRows {
					e = 2*digit(r, l, 0) - 31
				}
				x, y := multiple(e)
				if value[q.x[0].place][l].Cmp(times(x, scale, scale)) != 0 || value[q.n[0].place][l].Cmp(times(y, num(2), scale, scale, scale)) != 0 {
					t.Fatalf("not %d·P in row %d, lane %d", e, r, l)
				}
			}
		}
	}
}

// evaluate runs a graph on bytes, by base register. lanes has the masks that the text sets, and digits what arrives.
func evaluate(g *graph, memory map[Register][]byte, lanes map[int]int, digits map[int][4]uint64) {
	known := map[*value][4]uint64{}
	of := func(x *value) (w [4]uint64) {
		for l := range w {
			switch {
			case x.op == "arrives":
				w[l] = digits[x.reg][l]
			case !x.loaded():
				w[l] = known[x][l]
			case x.words != nil || x.address.Base == RAX:
				w[l] = uint64(x.ranges[l].lo)
			default:
				w[l] = binary.LittleEndian.Uint64(memory[x.address.Base][x.address.Disp+8*l*oneIf(x.op != "VPBROADCASTQ"):])
			}
		}
		return w
	}
	for _, v := range g.values {
		n := len(v.in)
		old, a, b := of(v.in[0]), of(v.in[max(n-2, 0)]), of(v.in[n-1])
		r := old
		for l := range r {
			if mask, set := lanes[v.mask]; set && !has(mask, l) {
				continue
			}
			switch v.op {
			case "store":
				binary.LittleEndian.PutUint64(memory[v.address.Base][v.address.Disp+8*l:], b[l])
			case "VPADDQ":
				r[l] = a[l] + b[l]
			case "VPSUBQ":
				r[l] = a[l] - b[l]
			case "VPANDQ":
				r[l] = a[l] & b[l]
			case "VPSRLVQ":
				r[l] = a[l] >> b[l]
			case "VPSRLQ":
				r[l] = b[l] >> v.imm
			case "VPSLLQ":
				r[l] = b[l] << v.imm
			case "VPSRAQ":
				r[l] = uint64(int64(b[l]) >> v.imm)
			case "VMOVDQA64":
				r[l] = b[l]
			case "VPERMI2Q":
				r[l] = slices.Concat(a[:], b[:])[old[l]&7]
			case "VPERMT2Q":
				r[l] = slices.Concat(old[:], b[:])[a[l]&7]
			case "VPTERNLOGQ":
				r[l] = 0
				for i := range 64 {
					r[l] |= uint64(v.imm) >> (old[l]>>i&1<<2 | a[l]>>i&1<<1 | b[l]>>i&1) & 1 << i
				}
			default:
				panic(v.op)
			}
		}
		known[v] = r
	}
}

// elementAt reads lane l of four elements.
func elementAt(memory []byte, l int) *big.Int {
	x := new(big.Int)
	for i, k := range ifma521.limb {
		limb := new(big.Int).SetUint64(binary.LittleEndian.Uint64(memory[32*k+8*l:]))
		x.Add(x, limb.Lsh(limb, uint(ifma521.at[i])))
	}
	return x.Mod(x, ifma521.prime)
}

// TestWindowDigits521 follows scalars through the texts for digits and entries, with the multiple j in the place of n of
// j·P, and through the steps of the chain. tests/routine_test.c runs the whole.
func TestWindowDigits521(t *testing.T) {
	n, num := elliptic.P521().Params().N, big.NewInt
	m, _, _ := paired521()
	table, _ := m.tables521()
	order := []uint64{1, 3, 5, 7, 15, 13, 11, 9, 17, 19, 21, 23, 31, 29, 27, 25}
	tables := make([]byte, 16*slotBytes)
	for i, j := range order {
		binary.LittleEndian.PutUint64(tables[slotBytes*(i/4)+8*(i%4):], j)
		for k, x := range multiple521(1) { // −32j
			binary.LittleEndian.PutUint64(tables[slotBytes*(8+i/4)+32*k+8*(i%4):], uint64(x)-32*j*uint64(oneIf(k == 0)))
		}
	}
	scalars := []*big.Int{num(1), num(2), num(3), new(big.Int).Sub(n, num(1)), new(big.Int).Sub(n, num(2)), new(big.Int).Rsh(n, 1)}
	for range 20 {
		scalars = append(scalars, new(big.Int).Rand(noise, n))
	}
	for _, k := range scalars {
		c := newX86(func(f *file) { f.forIFMA = true; f.begin("odd"); oddScalar521(f); f.JMP(f.to("end")) })
		c.reg[name(RSI)], c.reg[name(RSP)] = atR14, 2*atR14
		for i := range 9 {
			c.put(atR14+8*i, new(big.Int).Rsh(k, uint(64*i)).Uint64())
		}
		c.run(func(string) {})
		frame, g := make([]byte, chainAt), newGraph()
		copy(frame, c.mem[2*atR14:2*atR14+72])
		windowDigits(g)
		evaluate(g, map[Register][]byte{RSP: frame}, nil, nil)
		var T [4*windowRows + 4]*big.Int
		for r := range windowRows + 1 {
			difference, _ := m.entries(table, 1, r, firstFactor)
			digits, lanes := map[int][4]uint64{}, map[int]int{}
			for i := range 2 {
				var d [4]uint64
				for l := range d {
					d[l] = binary.LittleEndian.Uint64(frame[digits2At+64*r+32*i+8*l:])
					lanes[lookMasks[3*i]] |= int(^d[l]>>3&1) << l
					lanes[lookMasks[3*i+1]] |= int(d[l]>>3&1) << l
					lanes[lookMasks[3*i+2]] |= int(d[l]>>63) << l
				}
				digits[14+i] = d
			}
			f, g, d, s := x86File(), newGraph(), make([]byte, slotBytes), make([]byte, slotBytes)
			f.forIFMA = true
			difference[0].by.own(f, g)
			evaluate(g, map[Register][]byte{RSI: tables, RDI: d, RBX: s}, lanes, digits)
			for l := range 4 {
				x := elementAt(s, l)
				if r == windowRows { // 2t
					x.Sub(x, elementAt(d, l)).Mod(x, ifma521.prime)
				}
				if x.BitLen() > 64 {
					x.Sub(x, ifma521.prime)
				}
				T[4*r+l] = x
			}
		}
		S := new(big.Int).Neg(T[51])
		for w := 50; w >= 0; w-- {
			S.Lsh(S, 10).Sub(S, T[w])
		}
		S.Mul(S, num(-2)).Add(S, T[52].Rsh(T[52], 1))
		if S.Sub(S, k).Mod(S, n).Sign() != 0 {
			t.Fatalf("the digits do not add up to %x", k)
		}
	}
}

// Rows come from limbs of 58 bits, and go across into lanes.
func TestAcross521(t *testing.T) {
	point, want := make([]byte, 8*27), [3]*big.Int{}
	for c := range want {
		want[c] = new(big.Int).Rand(noise, ifma521.prime)
		for j := range 9 {
			binary.LittleEndian.PutUint64(point[8*(9*c+j):], new(big.Int).Rsh(want[c], uint(58*j)).Uint64()&(1<<58-1))
		}
	}
	g, memory := &rows{graph: newGraph()}, map[Register][]byte{RDX: point, RDI: make([]byte, 3*rowBytes)}
	x, y, z := g.unpack58()
	for c, r := range []limbRow{x, y, z} {
		for v := range r {
			g.store(r[v], byteAt(rowBytes*c+32*v, RDI))
		}
	}
	evaluate(g.graph, memory, nil, nil)
	made, h := memory[RDI], newGraph()
	(&program{laneField: lanes521}).gathered(earlyN, 0, 0, 0, 0)[0].by.own(nil, h)
	out := make([]byte, slotBytes)
	evaluate(h, map[Register][]byte{RSI: made, RDX: made[rowBytes:], RCX: made[2*rowBytes:], R8: made, RDI: out}, nil, nil)
	for l := range 4 {
		if elementAt(out, l).Cmp(want[l%3]) != 0 {
			t.Error("lane ", l)
		}
	}
}
