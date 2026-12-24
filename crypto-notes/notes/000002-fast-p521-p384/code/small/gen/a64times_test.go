package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"strings"
	"testing"
)

type residues map[string]*big.Int

// run gives the names their values behind the text, modulo p.
func (s residues) run(text string) { workOut(formulas(text), elliptic.P521().Params().P, s, nil) }

// timesByTexts is [k]P as the texts and the digits of a64times.go give it. The texts are table, start, double, add and end.
func timesByTexts(texts [5]string, k, x, y, scale *big.Int) (*big.Int, *big.Int) {
	c := elliptic.P521().Params()
	power := func(a *big.Int, e int64) *big.Int { return new(big.Int).Exp(a, big.NewInt(e), c.P) }
	table := residues{"x0": new(big.Int).Mul(x, power(scale, 2)), "y": new(big.Int).Mul(y, power(scale, 3)), "scale": scale}
	table.run(texts[0])
	odd, flip := new(big.Int).Set(k), byte(0)
	if k.Bit(0) == 0 {
		odd, flip = odd.Sub(c.N, k), 255
	}
	bytes, s, d := make([]byte, 80), residues{"F0": table["F0"], "A": table["A"], "z": big.NewInt(1)}, digits521()
	for i, b := range odd.SetBit(odd, 522, 1).FillBytes(make([]byte, 80)) {
		bytes[79-i] = b
	}
	for i := 86; i >= 0; i-- {
		at, j := 12*(i/16), i%16
		v := bytes[at+int(d[0][j])]>>-d[2][j] | bytes[at+int(d[1][j])]<<d[3][j]
		minus := byte(255) * (1 - v>>5&1)
		name := big.NewInt(int64((v^minus)&31)*2 + 1).String()
		if s["x0"], s["y0"] = table["x"+name], table["y"+name]; minus^flip^d[4][j] != 0 {
			s["y0"] = new(big.Int).Neg(s["y0"])
		}
		for n := range 6 {
			if i == 86 {
				s.run(texts[1])
				break
			}
			s.run(texts[2+n/5])
		}
	}
	s.run(texts[4])
	if s["Zr"].Sign() == 0 {
		return s["Zr"], s["Zr"]
	}
	z := new(big.Int).ModInverse(s["Zr"], c.P)
	x, y = new(big.Int).Mul(s["Xr"], power(z, 2)), new(big.Int).Mul(s["Yr"], power(z, 3))
	return x.Mod(x, c.P), y.Mod(y, c.P)
}

func times521Texts() [5]string {
	return [5]string{oddMultiples521(), tangentStart, tangentDouble, tangentDoubleAdd, tangentEnd}
}

// timesRight tries scalars at the ends, and one whose digits name all entries.
func timesRight(texts [5]string, few bool) bool {
	c := elliptic.P521()
	all, n := new(big.Int), c.Params().N
	for i := range 86 {
		all.Add(all.Lsh(all, 6), big.NewInt(int64(i*37%64)))
	}
	scalars := []*big.Int{all}
	for i := int64(1); i < 130 && !few; i += 1 + i/8 {
		scalars = append(scalars, big.NewInt(i), new(big.Int).Sub(n, big.NewInt(i)))
	}
	px, py := c.ScalarBaseMult([]byte{7, 7})
	for _, k := range scalars {
		x, y := timesByTexts(texts, k, px, py, big.NewInt(12345))
		if u, v := c.ScalarMult(px, py, k.Bytes()); x.Cmp(u) != 0 || y.Cmp(v) != 0 {
			return false
		}
	}
	return true
}

func TestTimes521(t *testing.T) {
	if !timesRight(times521Texts(), false) {
		t.Fatal("wrong point")
	}
	// Each sign and each coefficient matters, but those of zero.
	for n, text := range times521Texts() {
		text = regexp.MustCompile("#.*").ReplaceAllString(text, "#")
		for _, at := range regexp.MustCompile(" [+-] |[ (][1-9][0-9]*\\*").FindAllStringIndex(text, -1) {
			wrong, word := times521Texts(), text[at[0]:at[0]+1]+"5*"
			if sign := text[at[0]+1]; sign == '+' || sign == '-' {
				word = " " + string('+'+'-'-sign) + " "
			}
			wrong[n] = text[:at[0]] + word + text[at[1]:]
			if timesRight(wrong, true) {
				t.Errorf("text %d passes with a change at %q", n, text[max(0, at[0]-12):at[1]])
			}
		}
	}
}

func TestTimes521Refusals(t *testing.T) {
	change := func(a, b string) func() {
		return func() {
			f := &file{print: printA64, names: map[string]string{"mem": "x28", "row": "x0", "pool": "x3", "far": "x27"}}
			timesStep(f, &[][2]uint64{}, strings.Replace(tangentDouble, a, b, 1))
		}
	}
	stops(t, map[string]func(){
		"a sum beyond 64 bits":               change("N0 ~ 2*F + G", "N0 ~ 4*F + G"),
		"a left factor that is not carried":  change("V = D", "V ~ D"),
		"a state beyond its range":           change("U ~ D + N", "U ~ 2*D + N"),
		"a coefficient that is not written":  change("X = 3*D + v", "X = 3*D + v + 32*z - 32*z"),
		"a sum that waits":                   change("v := X*g", "v := 2*X*g"),
		"a sum on the left":                  change("L = V*U", "L = (V + X)*U"),
		"a call":                             change("N = N0", "N = half(N0)"),
		"a word for turns":                   change("N = N0", "between: N = N0"),
		"an unknown word":                    change("N = N0", "soon: N = N0"),
		"an unknown operation":               change("3*D + v", "3*D / v"),
		"a square in the place of a product": change("z := Z*N", "z := Z*Z"),
		"an open product beyond its range":   change("z := Z*N", "z := Z*(3*N)"),
	})
}

// TestTimes521LookUp follows the text on a table of unknown words.
func TestTimes521LookUp(t *testing.T) {
	const mem = 1 << 20
	f, pool := &file{print: printA64, names: map[string]string{}}, [][2]uint64{}
	f.let("mem", "x28", "row", "x0", "left", "x1", "pool", "x27", "table", "x4", "scalar", "x6", "groups", "x7", "index", "v16")
	timesLookUp(f, &pool)
	for _, flip := range []int64{0, 255} {
		m, k, table := newRunner(f.String()), new(big.Int).Rand(random, power(521)), map[int]*form{}
		m.writes = func(at int64) bool { return mem+timesPlanes <= at && at < mem+timesF0 }
		m.set("x28", octets(small(mem), 8))
		m.set("v26.16b", slices.Repeat(octets(small(flip), 1), 16))
		m.write(mem+timesK, large(k.SetBit(k, 522, 1)), 80)
		for i, c := range pool {
			m.write(poolAt+int64(16*i), large(new(big.Int).SetUint64(c[0])), 8)
			m.write(poolAt+int64(16*i+8), large(new(big.Int).SetUint64(c[1])), 8)
		}
		for at := 0; at < 32*timesEntry; at += 8 {
			table[at] = anyIn(below(59))
			m.write(mem+timesRows+int64(at), table[at], 8)
		}
		for m.pc < len(m.lines) {
			m.pc++
			name, o := m.lines[m.pc-1][0], m.lines[m.pc-1][1:]
			of := func(n int) []octet { p, _ := m.place(o[n]); return slices.Clone(p) }
			bytes := func(op func(i int, a, b int64) octet) {
				out := of(1)
				for i := range out {
					out[i] = op(i, fixedValue(joined(of(len(o) - 2)[i:i+1]).bits(0, 8)), fixedValue(joined(of(len(o) - 1)[i:i+1]).bits(0, 8)))
				}
				m.set(o[0], out)
			}
			switch {
			case name == "address":
				m.set(o[0], octets(small(poolAt), 8))
			case name == "not":
				p := of(1)
				for i := range p {
					p[i].flip ^= 255
				}
				m.set(o[0], p)
			case name == "dup":
				r, lane, _ := strings.Cut(strings.NewReplacer(".b[", " ", ".b", " ", "]", "").Replace(strings.Join(o[1:], "")), " ")
				m.set(o[0], slices.Repeat(m.reg[r][integer(lane):][:1], 16))
			case name == "tbl" && len(o) == 3:
				bytes(func(_ int, _, b int64) octet { return of(1)[b] })
			case name == "cmtst":
				bytes(func(_ int, a, b int64) octet { return octet{x: small(int64(255 * oneIf(a&b != 0)))} })
			case name == "and":
				bytes(func(_ int, a, b int64) octet { return octet{x: small(a & b)} })
			case name == "ushl":
				bytes(func(_ int, a, b int64) octet { return octet{x: small(a << 8 >> (8 - int8(b)) & 255)} })
			default:
				m.step(name, o)
			}
		}
		for i := range 87 {
			d, row := 2*int(new(big.Int).Rsh(k, uint(6*i+1)).Uint64()&63)-63, int64(mem+timesRows+timesRow*i)
			for at := 0; at < timesEntry; at += 8 {
				if x := m.read(row+int64(at), 8).sub(table[max(d, -d)/2*timesEntry+at]); !x.known() || x.lo.Sign() != 0 {
					t.Fatal("another entry for digit", i)
				}
			}
			for at := range int64(16) {
				if fixedValue(m.read(row+timesEntry+at, 1)) != int64(255*oneIf((d < 0) != (i%2 == 0)))^flip {
					t.Fatal("another sign for digit", i)
				}
			}
		}
		for at := range int64(32 * timesEntry) {
			if m.memory[mem+timesPlanes+at].flip != int64(255*oneIf(at/32%8 == 7)) {
				t.Fatal("a plane of top bytes is not flipped")
			}
		}
	}
}

// stepsOfTimes follows the start, two windows of two doublings and an addition each, and the end, on unknown rows, as
// stepsOfComb does.
func stepsOfTimes(text string, mask int64) {
	const mem = stackAt - timesFrame - timesBelow
	p := elliptic.P521().Params().P
	defer func() { carried = nil }()
	carried = p
	_, data, _ := strings.Cut(text, "\nLtimes521_pool:")
	data, _, _ = strings.Cut(data, "\t.text")
	text = strings.Replace(text, "mov x1, #5", "mov x1, #1", 1)
	m := newRunner(strings.Replace(text, "address x3, Ltimes521_pool", fmt.Sprint("Lsteps:\nmov x3, #", poolAt), 1))
	for i, word := range regexp.MustCompile("0x[0-9a-f]+").FindAllString(data, -1) {
		x, _ := new(big.Int).SetString(word, 0)
		m.write(int64(poolAt+8*i), large(x), 8)
	}
	m.writes = func(at int64) bool {
		return mem+timesBelow <= at && at < mem+timesRows || memoryAt <= at && at < memoryAt+216
	}
	m.set("sp", octets(small(mem+timesBelow), 8))
	m.set("x28", octets(small(mem), 8))
	m.write(mem+timesR, small(memoryAt), 8)
	element := func(up int, at func(i int) int64) *big.Int {
		x := zero
		for i := range 9 {
			limb := anyIn(timesStored[i])
			m.write(mem+at(i), limb.shl(up), 8)
			x = x.add(limb.shl(58 * i))
		}
		return x.sample(p)
	}
	lane := func(from int64) func(i int) int64 {
		m.write(mem+from+72, anyIn(below(64)), 8)
		return func(i int) int64 { return from + int64(8*slices.Index(limbInLane[:], i)) }
	}
	want := residues{"A": element(0, lane(timesA)), "F0": element(3, lane(timesF0+80)), "z": big.NewInt(1)}
	m.pc, m.loses = m.label("Lsteps"), true
	follow := carrying(m)
	for n, i := range []int64{86, 1, 0} {
		row := timesRows + timesRow*i
		m.write(mem+row+timesEntry, large(new(big.Int).Mul(big.NewInt(mask), below(128).hi)), 16)
		want["x0"] = element(0, func(i int) int64 { return row + limbAt(i, 0) })
		want["y0"] = element(0, func(i int) int64 { return row + limbAt(i, 1) })
		want["y0"].Mul(want["y0"], big.NewInt(1-2*mask))
		want.run([]string{tangentStart, tangentDouble}[oneIf(n > 0)])
		if n > 0 {
			want.run(tangentDoubleAdd)
		}
	}
	follow("Ltimes521_window")
	m.set("x0", octets(small(mem+timesRows+2*timesRow), 8))
	follow("Ltimes521_end")
	want.run(tangentEnd)
	for e, name := range []string{"Xr", "Yr", "Zr"} {
		x := zero
		for i := range 9 {
			limb := m.read(int64(memoryAt+72*e+8*i), 8)
			limb.within(below(62))
			x = x.add(limb.shl(58 * i))
		}
		if x.sample(p).Cmp(want[name]) != 0 {
			panic("another " + name)
		}
	}
}

func TestTimes521Text(t *testing.T) {
	_, text, _ := strings.Cut(written521(), "\nLtimes521_piece:")
	stepsOfTimes(text, 0)
	stepsOfTimes(text, 1)
	changed := func(from, to string) func() {
		before, after, _ := strings.Cut(text, "\nLtimes521_double:")
		return func() { stepsOfTimes(before+"\nLtimes521_double:"+strings.Replace(after, from, to, 1), 1) }
	}
	stops(t, map[string]func(){
		"signed": changed("smulh", "umulh"), "carry": changed("adc x", "add x"), "cut": changed("v28.16b", "v27.16b"),
		"sign": changed("bit v", "eor v"), "one": func() { stepsOfTimes(strings.Replace(text, "mov x1, #64", "mov x1, #32", 1), 0) },
	})
}

// TestTangent521 compares the steps with the formulas of gen/chains, on any numbers.
func TestTangent521(t *testing.T) {
	p := elliptic.P521().Params().P
	catalogue := func(s residues, lines ...string) residues {
		f, names, value := &formula{terms: map[string]*node{}, zero: &node{}, one: &node{weight: 1}}, map[string]*node{}, map[*node]*big.Int{}
		value[f.zero], value[f.one] = big.NewInt(0), big.NewInt(1)
		for name, x := range s {
			names[name] = &node{weight: 1}
			value[names[name]] = x
		}
		f.run(lines, names, nil)
		var of func(n *node) *big.Int
		of = func(n *node) *big.Int {
			if value[n] == nil {
				x := new(big.Int)
				map[string]func(a, b *big.Int) *big.Int{"ADD": x.Add, "SUB": x.Sub, "MUL": x.Mul, "SQR": x.Mul}[n.code](of(n.a), of(n.b))
				value[n] = x.Mod(x, p)
			}
			return value[n]
		}
		out := residues{}
		for name, n := range names {
			out[name] = of(n)
		}
		return out
	}
	const double = "X N Z U V F = dbl-tangent-uvf-4m3s X N Z U V F"
	for text, lines := range map[string][]string{tangentDouble: {double},
		tangentDoubleAdd: {double, "X = 9 X", "N = 27 N", "Z = 3 Z", "n = 2 y0", "X N Z U V F = madd-tangent-neg-7m4s X N Z x0 n"}} {
		s := residues{}
		for _, name := range strings.Fields("X N Z U V F x0 y0") {
			s[name] = new(big.Int).Rand(random, p)
		}
		theirs := catalogue(s, append(lines, "X = 3 X", "z = Z", "g = N^2")...)
		s.run("X = 3*X\nz = Z\ng := N*N")
		s.run(text)
		for _, name := range strings.Fields("X N U V F z g") {
			if s[name].Cmp(theirs[name]) != 0 {
				t.Error("another", name)
			}
		}
	}
}

// over stops unless (x, n) over z is [k]G, with n = 2y, or y if half.
func over(x, n, z *big.Int, k int64, half bool) {
	c := elliptic.P521()
	u, v := c.ScalarBaseMult(big.NewInt(max(k, -k)).Bytes())
	zz := new(big.Int).Mul(z, z)
	congruent(c.Params().P, large(x), large(u.Mul(u, zz)))
	congruent(c.Params().P, large(n), large(v.Mul(v, zz).Mul(v, z).Mul(v, big.NewInt(k/max(k, -k)*int64(2-oneIf(half))))))
	require(!divides(c.Params().P, large(z)), "Z is zero")
}

// TestOddMultiples521 holds the remarks in the text against the curve.
func TestOddMultiples521(t *testing.T) {
	c := elliptic.P521().Params()
	s := residues{"x0": c.Gx, "y": c.Gy, "scale": big.NewInt(7)}
	s.run("x0 = 49*x0\ny = 343*y")
	s.run(oddMultiples521())
	s.run("Z0 = Za*s\nZ6 = Zs*N6\nZ12 = Z6*n12\nZ24 = Z12*N24\nx6 = D3 + b3\nx12 = D6 + b6\nx24 = D12 + b12\nx48 = D24 + b24")
	for _, claim := range strings.Split("xa na Z0 1;xc nc Z0 3;xb nb Zs 1;b3 G3 Zs 3;x6 N6 Zs -6;x12 n12 Z6 -12;x24 N24 Z12 24;"+
		"x12b N12b Z24 -12;b24 G24 Z24 24;x48 N48 Z24 -48;a1 n1 Z1 1;a3 n3 Z1 3;a5 n5 Z1 5;a7 n7 Z1 7;"+
		"a12 M12 Z1 -12;a24 n24 Z1 24;a36 n36 Z1 36;a48 M48 Z1 -48;a60 n60 Z1 60", ";") {
		w := strings.Fields(claim)
		over(s[w[0]], s[w[1]], s[w[2]], int64(integer(w[3])), false)
	}
	for k := int64(1); k < 64; k += 2 {
		over(s[fmt.Sprint("x", k)], s[fmt.Sprint("y", k)], s["F0"], k, true)
	}
}

// wholeTimes521 follows the text on k and G at a scale, from stale registers and a stale stack. It compares each row with the
// digit of k. Unless all, it then leaves out the windows 85 to 2, which are even in number and so keep the sign.
// It returns the trace.
func wholeTimes521(text string, k *big.Int, all bool) []int64 {
	const name, mem = "Lfastp521_core_mul_a64_v2", stackAt - 160 - timesFrame - timesBelow
	c, m := elliptic.P521().Params(), newRunner(text)
	_, data, _ := strings.Cut(text, "\nLtimes521_pool:")
	data, _, _ = strings.Cut(data, "\t.text")
	pool, _, _ := strings.Cut(data, "Ltimes521_rows:")
	m.data["Ltimes521_pool"], m.data["Ltimes521_rows"] = poolAt, int64(poolAt+8*strings.Count(pool, "0x"))
	for i, word := range regexp.MustCompile("0x[0-9a-f]+").FindAllString(data, -1) {
		x, _ := new(big.Int).SetString(word, 0)
		m.write(int64(poolAt+8*i), large(x), 8)
	}
	stack := int64(stackOf(name))
	m.writes = func(at int64) bool { return stackAt-stack <= at && at < stackAt || memoryAt <= at && at < memoryAt+216 }
	for at := int64(8); at <= stack; at += 8 {
		m.write(stackAt-at, large(new(big.Int).Rand(random, power(64))), 8)
	}
	for r := range 32 {
		m.set(fmt.Sprint("q", r), octets(large(new(big.Int).Rand(random, power(128))), 16))
		m.set(fmt.Sprint("x", r), octets(large(new(big.Int).Rand(random, power(63))), 8))
	}
	for r, at := range map[string]int64{"x0": memoryAt, "x1": memoryAt + 256, "x2": memoryAt + 512, "sp": stackAt} {
		m.set(r, octets(small(at), 8))
	}
	s := residues{"x": c.Gx, "y": c.Gy, "z": new(big.Int).Rand(random, c.P)}
	s.run("zz = z*z\nx = x*zz\ny = y*zz\ny = y*z")
	for i := range 9 {
		m.write(int64(memoryAt+256+8*i), large(k).bits(64*i, 64*i+64), 8)
		for e, name := range []string{"x", "y", "z"} {
			m.write(int64(memoryAt+512+72*e+8*i), large(s[name]).bits(58*i, 58*i+58), 8)
		}
	}
	number := func(at func(i int) int64) *big.Int {
		x := zero
		for i := range 9 {
			x = x.add(m.read(at(i), 8).bits(0, 64).shl(58 * i))
		}
		return x.lo
	}
	m.pc = m.label(name)
	m.run("Ltimes521_window")
	odd, sign, digits := k, int64(1), [87]int64{}
	if k.Bit(0) == 0 {
		odd, sign = new(big.Int).Sub(c.N, k), -1
	}
	f0, sum := number(func(i int) int64 { return mem + timesF0 + int64(8*slices.Index(limbInLane[:], i)) }), new(big.Int)
	for i := 86; i >= 0; i-- {
		d, row := 2*int64(new(big.Int).Rsh(new(big.Int).SetBit(odd, 522, 1), uint(6*i+1)).Uint64()&63)-63, mem+timesRows+timesRow*int64(i)
		digits[i], sum = sign*d, sum.Lsh(sum, 6).Add(sum, big.NewInt(d))
		over(number(func(i int) int64 { return row + limbAt(i, 0) }), number(func(i int) int64 { return row + limbAt(i, 1) }), f0, max(d, -d), true)
		minus := below(128 * oneIf((digits[i] < 0) != (i%2 == 0))).hi
		require(m.read(row+timesEntry, 16).bits(0, 128).lo.Cmp(minus) == 0, "another sign")
	}
	require(sum.Cmp(odd) == 0 && fixedValue(m.get("x0")) == mem+timesRows+86*timesRow, "another scalar")
	if !all {
		m.set("x0", octets(small(mem+timesRows+2*timesRow), 8))
		k = big.NewInt(digits[86]*64*64 + digits[1]*64 + digits[0])
		k.Mod(k, c.N)
	}
	m.run("Ltimes521_end")
	var r [3]*form
	for e := range r {
		r[e] = large(number(func(i int) int64 { return int64(memoryAt + 72*e + 8*i) }))
	}
	x, y := elliptic.P521().ScalarBaseMult(k.Bytes())
	congruent(c.P, r[0], large(x).mul(r[2]).mul(r[2]))
	congruent(c.P, r[1], large(y).mul(r[2]).mul(r[2]).mul(r[2]))
	require(!divides(c.P, r[2]), "Z is zero")
	return m.trace
}

func alikeTimes521(text string) {
	alike521(func(k *big.Int) []int64 { return wholeTimes521(text, k, false) })
}

func TestTimes521Whole(t *testing.T) {
	alikeTimes521(written521())
	wholeTimes521(written521(), big.NewInt(1), false)
	wholeTimes521(written521(), new(big.Int).Sub(elliptic.P521().Params().N, big.NewInt(2*73)), true) // see the argument for i = 0
}

func TestTimes521WholeRefusals(t *testing.T) {
	text, k := written521(), new(big.Int).Lsh(below(500).hi, 1) // even, and n − k borrows
	changed := func(label, from, to string) string { return replaced(text, label, from, to) }
	const name = "Lfastp521_core_mul_a64_v2"
	whole := func(label, from, to string) func() {
		return func() { wholeTimes521(changed(label, from, to), k, false) }
	}
	stops(t, map[string]func(){
		"top": whole(name, "#0x400", "#0x800"), "odd": whole(name, "xzr, ne", "xzr, eq"), "borrow": whole(name, "sbcs x", "subs x"),
		"term": whole("Ltimes521_minus", "sub v4", "add v4"), "shift": whole("Ltimes521_call", "lsl #6", "lsl #5"),
		"multiple": whole("Ltimes521_other", "v28", "v27"), "factor": whole("Ltimes521_factor", "#3", "#2"),
		"entry": whole("Ltimes521_last", "lsl #3", "lsl #4"), "leaf": whole("Ltimes521_call2", "_sm", "_mm"),
		"row":  whole("Ltimes521_rows", "01001a, ", "05001a, "),
		"flip": whole("Ltimes521_done", "ld1r {v26.16b}, [x6]", "movi v26.16b, #0"), "digits": whole("Ltimes521_digits", "#12", "#13"),
		"doublings": whole("Ltimes521_window", "mov x1, #5", "mov x1, #4"),
		"branch":    func() { alikeTimes521(changed(name, "ands xzr", "tbz x8, #1, Lskip\n\thint #0\nLskip:\n\tands xzr")) },
		"high word": func() {
			alikeTimes521(changed(name, "csel x16", "tbz x13, #1, Lskip\n\thint #0\nLskip:\n\tcsel x16"))
		},
		"address": func() { alikeTimes521(changed(name, "ands xzr", "and x5, x8, #8\n\tldr x5, [x1, x5]\n\tands xzr")) },
	})
}

func TestTurnRowsRefusals(t *testing.T) {
	sum := func(l *turnRows, x *entry, times int) func() {
		return func() { // 32p − 31x
			pool, terms := [][2]uint64{}, []*fiveVectors{{r: tightLimbs}}
			h := newHybrid(&pool)
			for n := range terms[0].v {
				terms[0].v[n] = h.lent(n)
			}
			y := &fiveVectors{r: h.sum([]int{-31}, terms, nothingLater).r}
			l.sum(&entry{terms: []*entry{x}, times: []int{-31}}, nil, times, terms, nothingLater, y)
		}
	}
	input := &entry{at: timesRows, given: stored521(timesRows, tightLimbs)}
	sum(&turnRows{}, input, 5)()
	stops(t, map[string]func(){
		"multiple": sum(&turnRows{}, input, -2), "large multiple": sum(&turnRows{}, input, 6), "overwritten": sum(&turnRows{kept: true}, input, 5),
		"not carried": sum(&turnRows{}, &entry{}, 5), "spare": sum(&turnRows{}, &entry{carried: true, at: timesBelow}, 5),
		"place": sum(&turnRows{}, &entry{carried: true, at: 8}, 5), "far": sum(&turnRows{}, &entry{carried: true, at: 32 << 10}, 5),
		"small multiple": sum(&turnRows{}, input, 4),
		"factor":         func() { (&turnRows{}).factor(&entry{uses: "rs"}) },
	})
}

// tableOfTimes follows the rows of the table on unknown limbs, as stepsOfComb follows the steps.
func tableOfTimes(text string) {
	const mem = stackAt - 160 - timesFrame - timesBelow
	c := elliptic.P521().Params()
	defer func() { carried = nil }()
	carried = c.P
	m := newRunner(text)
	_, data, _ := strings.Cut(text, "\nLtimes521_pool:")
	data, _, _ = strings.Cut(data, "\t.text")
	pool, _, _ := strings.Cut(data, "Ltimes521_rows:")
	m.data["Ltimes521_pool"], m.data["Ltimes521_rows"] = poolAt, int64(poolAt+8*strings.Count(pool, "0x"))
	for i, word := range regexp.MustCompile("0x[0-9a-f]+").FindAllString(data, -1) {
		x, _ := new(big.Int).SetString(word, 0)
		m.write(int64(poolAt+8*i), large(x), 8)
	}
	m.writes = func(at int64) bool { return mem+timesBelow <= at && at < stackAt }
	for _, r := range append(xs(0, 30), keptVectors...) {
		m.set(r, octets(zero, 8))
	}
	for r, at := range map[string]int64{"x0": memoryAt, "x1": memoryAt + 256, "x2": memoryAt + 512, "sp": stackAt} {
		m.set(r, octets(small(at), 8))
	}
	m.write(memoryAt+256, small(1), 72)
	for e, x := range []*big.Int{c.Gx, c.Gy, big.NewInt(1)} {
		for i := range 9 {
			m.write(int64(memoryAt+512+72*e+8*i), anyIn(unsigned(58)), 8)
			samples[len(samples)-1] = large(x).bits(58*i, 58*i+58).lo
		}
	}
	m.pc, m.loses = m.label("Lfastp521_core_mul_a64_v2"), true
	carrying(m)("Ltimes521_done")
	stored := func(at func(i int) int64) *big.Int {
		x := zero
		for i := range 9 {
			limb := m.read(mem+at(i), 8).bits(0, 64)
			limb.within(timesStored[i])
			x = x.add(limb.shl(58 * i))
		}
		return x.sample(c.P)
	}
	f0 := stored(func(i int) int64 { return timesF0 + int64(8*slices.Index(limbInLane[:], i)) })
	for k := range int64(32) {
		entry := func(y int) *big.Int {
			return stored(func(i int) int64 { return timesRows + timesEntry*k + limbAt(i, y) })
		}
		over(entry(0), entry(1), f0, 2*k+1, true)
	}
}

func TestTimes521Table(t *testing.T) {
	tableOfTimes(written())
	stops(t, map[string]func(){
		"multiple": func() { tableOfTimes(replaced(written(), "Ltimes521_rows", "0x4e83000a", "0x4e83001a")) },
	})
}
