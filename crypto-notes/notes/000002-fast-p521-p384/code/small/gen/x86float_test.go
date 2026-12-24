package main

import (
	"crypto/elliptic"
	"math"
	"math/big"
	"testing"
)

// The instructions of the routines in floating point. A result that is not 0 or a normal number stops the test.
func init() {
	type lanes = [4]uint64
	for name, f := range map[string]func(x, y, old float64) float64{
		"VADDPD": func(x, y, _ float64) float64 { return y + x }, "VSUBPD": func(x, y, _ float64) float64 { return y - x },
		"VMULPD": func(x, y, _ float64) float64 { return y * x }, "VFMADD231PD": math.FMA,
		"VFMSUB231PD": func(x, y, old float64) float64 { return math.FMA(x, y, -old) },
	} {
		moreVector[name] = func(l uint64, x, y, _, old lanes, _ *int) uint64 {
			z := f(math.Float64frombits(x[l]), math.Float64frombits(y[l]), math.Float64frombits(old[l]))
			require(z == 0 || 1 <= math.Abs(z) && math.Abs(z) < 0x1p110, "no normal number")
			return math.Float64bits(z)
		}
	}
	for name, f := range map[string]func(l uint64, x, y, z lanes) uint64{
		"VMOVUPD":      func(l uint64, x, _, _ lanes) uint64 { return x[l] },
		"VXORPD":       func(l uint64, x, y, _ lanes) uint64 { return x[l] ^ y[l] },
		"VBROADCASTSD": func(_ uint64, x, _, _ lanes) uint64 { return x[0] },
		"VMOVHPD":      func(l uint64, x, y, _ lanes) uint64 { return []uint64{y[0], x[0]}[l%2] },
		"VINSERTF128":  func(l uint64, x, y, z lanes) uint64 { return map[bool]uint64{true: y[l%2], false: z[l]}[l/2 == x[0]] },
		"VPERMPD":      func(l uint64, x, y, _ lanes) uint64 { return y[x[0]>>(2*l)&3] },
		"VPERMILPD":    func(l uint64, x, y, _ lanes) uint64 { return y[l&2+x[0]>>l&1] },
		"VPBLENDW": func(l uint64, x, y, z lanes) (w uint64) {
			for k := range uint64(4) {
				w |= [2]lanes{z, y}[x[0]>>(l%2*4+k)&1][l] & (0xffff << (16 * k))
			}
			return w
		},
	} {
		moreVector[name] = func(l uint64, x, y, z, _ lanes, _ *int) uint64 { return f(l, x, y, z) }
	}
	moreVector["VMOVSD"] = func(_ uint64, x, _, _, _ lanes, n *int) uint64 { *n = 1; return x[0] }
}

// TestSums runs the text of a sum for every order of lanes.
func TestSums(t *testing.T) {
	for order := range 256 {
		from, times := func(l int) int { return order >> (2 * l) & 3 }, func(l int) int { return 1 + l*(order>>1&1) }
		c := newX86(func(f *file) {
			f.begin("test", "")
			m, q := new(fpPlan), fpQuad{}
			for l := range q {
				q[l] = m.placed(fpState).lanes()[from(l)].by(int(times(l))).less(m.placed(fpColumns).lanes()[l])
			}
			m.put(q, &fpHeld{most: [4]float64{1 << 52, 1 << 52, 1 << 52, 1 << 52}, at: fpPlace(0)})
			m.emit(f, order&4 == 0)
			f.RET()
			fpData(f)
		})
		for i := range 32 {
			c.put(fpPlace(fpState).Disp+8*i, math.Float64bits(float64(100+i)))
			c.put(fpPlace(fpColumns).Disp+8*i, math.Float64bits(float64(i)))
		}
		c.run(func(string) {})
		for i := range 32 {
			if got, l := math.Float64frombits(c.at(fpPlace(0).Disp+8*i)), i%4; got != float64(times(l)*(100+i-l+from(l))-i) {
				t.Fatalf("order %x, word %d: %v", order, i, got)
			}
		}
	}
}

// TestOpenText runs both routines whole. Digits are indexes, so addresses differ, but not the sequence of instructions.
func TestOpenText(t *testing.T) {
	c, curve := newX86(openRoutines), elliptic.P384()
	n, one := curve.Params().N, big.NewInt(1)
	part := func(d int64) *big.Int { // extreme digits
		x := new(big.Int).Lsh(one, 383)
		return x.Div(x.Sub(x, one), big.NewInt(d))
	}
	for _, r := range routines("OPEN", 384) {
		paths := map[string]bool{}
		for _, k := range []*big.Int{one, big.NewInt(2), new(big.Int).Sub(n, one), new(big.Int).Sub(n, big.NewInt(2)), new(big.Int).Rsh(n, 1),
			part(1), part(3), part(5), part(15), part(1<<48 - 1), part(1<<48 + 1), new(big.Int).Rand(noise, n), new(big.Int).Rand(noise, n)} {
			px, py := curve.ScalarBaseMult(new(big.Int).Rand(noise, n).Bytes())
			path := []byte{}
			if !c.routine(r, k, px, py, one, func(label string) { path = append(path, label...) }) {
				t.Errorf("%s: not the multiple by %x", r.symbol, k)
			}
			paths[string(path)] = true
		}
		if len(paths) > 1 {
			t.Error(r.symbol, ": the sequence depends on the scalar or the point")
		}
	}
}

// The end of both routines turns limbs at their bounds, of either sign, into words.
func TestOpenWords(t *testing.T) {
	c := newX86(openRoutines, "open384chain_words")
	const result = 60000
	for signs := range 256 {
		want := new(big.Int)
		for i := 7; i >= 0; i-- {
			limb := int64(fpUnit) * int64(1-2*(signs>>i&1))
			want.Add(want.Lsh(want, 48), big.NewInt(limb))
			for l := range 4 {
				c.put(fpPlace(fpColumns).Disp+32*i+8*l, math.Float64bits(float64(limb)))
			}
		}
		c.put(fpResult.Disp, result)
		c.run(func(string) {})
		want.Mod(want, p384)
		for i := range 18 {
			if c.at(result+8*i) != new(big.Int).Rsh(want, uint(64*(i%6))).Uint64() {
				t.Fatalf("signs %b, word %d", signs, i)
			}
		}
	}
}
