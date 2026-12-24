package main

import (
	"crypto/elliptic"
	"math/big"
	"slices"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

var curve384 = elliptic.P384()
var delta384 = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 384), curve384.Params().P)

// edgy384 draws a value of a class, often at its ends or of extreme words.
func edgy384(class int) *big.Int {
	x, most := new(big.Int), prime384
	if class == unbound {
		most = new(big.Int).Sub(new(big.Int).Add(prime384, delta384), big.NewInt(1))
	}
	for range 6 {
		x.Lsh(x, 64).Or(x, new(big.Int).SetUint64([]uint64{0, 1, 1<<64 - 1, 1<<64 - 2, 1<<32 - 1, 1<<64 - 1<<32, noise.Uint64()}[noise.Intn(7)]))
	}
	if small := big.NewInt(noise.Int63n(3)); noise.Intn(4) == 0 {
		x = []*big.Int{small, new(big.Int).Sub(most, small)}[noise.Intn(2)]
	}
	if x.Mod(x, new(big.Int).Add(most, big.NewInt(1))); class == aboveH {
		x.Add(x, new(big.Int).Rsh(delta384, 1))
	}
	return x
}

// The code for a line gives its value in the range that ranges384 has found, for all operands in theirs.
func TestCodeOfLines384(t *testing.T) {
	for _, c := range []struct{ text, result string }{
		{"r = a*b", ""}, {"r = a*a", ""}, {"r = -a*b", ""}, {"r = -a*a", ""}, {"r = a*b - s", ""}, {"r = a*b + c", ""},
		{"r = a*a - 2*s", ""}, {"r = a*a + 2*c", ""}, {"r = a*b + c*c", ""}, {"r = a*b + c*a", ""}, {"r = a*a + 2*b*c", ""},
		{"r = a*a - 2*s - t", "r"}, {"r ~ a - s", ""}, {"r = s - t", "r"}, {"r ~ a + s", ""}, {"r = s + t", "r"}, {"r ~ 2*s", ""},
		{"r = 2*s", "r"}, {"r ~ 2*s + s", ""}, {"r = half(s)", "r"}, {"r ~ half(a)", ""}, {"r = u + v", "r"}, {"r = u - v", "r"}, {"r = u + u", "r"},
		{"x = a*b; y = x - s; r ~ y + t", ""}, {"x = a*b; r = x - x", ""}, {"x = -a*b; r = x - s", "r"}, {"x ~ 2*s; r = a*x + x*x", ""},
	} {
		for _, how := range []int{inPlace384, mixed, byCalls} {
			p := newLines()
			p.pin("a b c s t u v r", roomOf384, 48)
			classes := map[string]int{"a b c": unbound, "s t": upToP, "u v": aboveH}
			for names, class := range classes {
				p.given(names, class)
			}
			p.run(c.text)
			p.split()
			p.place(roomOf384+8*48, 48)
			if how != inPlace384 && c.text == "r = a*a + 2*c" { // has no leaf
				continue
			}
			free := strings.Fields("a b c u v r")
			if c.result != "" {
				free = free[:5]
			}
			m := newX86(func(f *file) {
				g := &writer384{f, map[string]func(){}, map[string]bool{}}
				f.begin("line")
				g.write(p, ranges384(p, free...), how)
				f.RET()
				g.finish()
			}, "line")
			for range 600 {
				given := map[string]*big.Int{}
				for names, class := range classes {
					for _, name := range strings.Fields(names) {
						x := edgy384(class)
						m.putWords(atR14+p.fixed[name], x)
						if class == aboveH {
							x.Sub(x, new(big.Int).Rsh(delta384, 1))
						}
						given[name] = x
					}
				}
				m.through(atR14 + intoFrame)
				got := m.getWords(atR14 + p.fixed["r"])
				if p.now["r"].class == upToP && got.Cmp(prime384) > 0 || got.Mod(got, prime384).Cmp(p.worked(prime384, given)["r"]) != 0 {
					t.Fatal(c.text, how, given)
				}
			}
		}
	}
}

func (c *x86) putWords(at int, x *big.Int) {
	for i := range 6 {
		c.put(at+8*i, new(big.Int).Rsh(x, uint(64*i)).Uint64())
	}
}

func (c *x86) getWords(at int) *big.Int {
	x := new(big.Int)
	for i := 5; i >= 0; i-- {
		x.Lsh(x, 64).Or(x, new(big.Int).SetUint64(c.at(at+8*i)))
	}
	return x
}

// through runs the first unit with its calls, from noise in all registers but SP and SI.
func (c *x86) through(si int) {
	for _, r := range slices.Concat(kept, acc, []GPPhysical{RAX, RCX, RDX, RDI}) {
		c.reg[name(r)] = noise.Uint64()
	}
	c.reg[name(RSP)], c.reg[name(RSI)] = atR14, uint64(si)
	c.run(func(string) {})
}

// The signs that recode stores add up to an odd k' that is k or −k, as DI says, and with away neither n nor n − 102.
func TestRecode384(t *testing.T) {
	n, one := curve384.Params().N, big.NewInt(1)
	for _, away := range []bool{false, true} {
		m := newX86(func(f *file) {
			f.begin("recode")
			recode(f, 0, away)
			f.RET()
		})
		for i := range int64(1200) {
			k := []*big.Int{big.NewInt(i/3 + 1), new(big.Int).Sub(n, big.NewInt(i/3+1)), new(big.Int).Rand(noise, n)}[i%3]
			m.putWords(atR14+128, k)
			m.through(atR14 + 128)
			odd := m.getWords(atR14)
			top := odd.Bit(383)
			odd.SetBit(odd, 383, 0).Lsh(odd, 1).Add(odd, one)
			below := new(big.Int).Sub(n, odd)
			sum, minus := new(big.Int).Sub(odd, k), m.reg[name(RDI)]
			if minus != 0 {
				sum.Add(odd, k)
			}
			if top != 1 || minus != 0 && minus+1 != 0 || sum.Mod(sum, n).Sign() != 0 || below.Cmp(big.NewInt(-254)) < 0 ||
				!away && below.Sign() <= 0 || away && below.Sign() >= 0 && below.Cmp(big.NewInt(256)) < 0 {
				t.Fatal(away, k)
			}
		}
	}
}

// at384 says whether (x, y) is [k]G at the scale F, where y has the factor c.
func at384(x, y, F *big.Int, c, k int64) bool {
	X, Y := curve384.ScalarBaseMult(big.NewInt(max(k, -k)).Bytes())
	F2 := new(big.Int).Mul(F, F)
	Y.Mul(Y, big.NewInt(c*k/max(k, -k))).Mul(Y, F2).Mul(Y, F)
	return F.Sign() != 0 && X.Mul(X, F2).Mod(X, prime384).Cmp(x) == 0 && Y.Mod(Y, prime384).Cmp(y) == 0
}

// scaled384 is [k]G at the scale F, with x times a and y times b.
func scaled384(k int64, F *big.Int, a, b *big.Int) (x, y *big.Int) {
	x, y = curve384.ScalarBaseMult(big.NewInt(max(k, -k)).Bytes())
	x.Mul(x, F).Mul(x, F).Mul(x, a)
	y.Mul(y, F).Mul(y, F).Mul(y, F).Mul(y, b).Mul(y, big.NewInt(k/max(k, -k)))
	return x.Mod(x, prime384), y.Mod(y, prime384)
}

// window384 says whether the lines of a window take [a]G and the entry [d]G to −[64a + d]G.
func window384(start, tangent, double, add string) bool {
	one, two, F := big.NewInt(1), big.NewInt(2), edgy384(upToP)
	F.SetBit(F, 383, 0).SetBit(F, 7, 1)
	s := map[string]*big.Int{"F": F, "Z": one}
	s["X"], s["N"] = scaled384(5, F, one, two)
	x, n := scaled384(-63, F, one, two)
	run := func(text string) {
		p := state384("X N Z F g")
		p.row("x", 0, upToP)
		p.row("n", 48, upToP)
		p.run(text)
		p.split()
		p.place(stateAt384+6*48, 48)
		s["x"], s["n"] = x, n
		s = p.worked(prime384, s)
	}
	run(start)
	for _, k := range []int64{-(64*5 - 63), 64*(64*5-63) + 63} {
		for i := range 6 {
			if run(double); i < 5 {
				run(tangent)
			}
		}
		if run(add); !at384(s["X"], s["N"], new(big.Int).Mul(F, s["Z"]), 2, k) {
			return false
		}
	}
	run(end384x)
	return at384(s["X"], s["N"], s["Z"], 1, 64*(64*5-63)+63)
}

func TestLinesOfPoints384(t *testing.T) {
	if !window384(start384x, tangent384, double384x, add384x) {
		t.Error("a window")
	}
	for _, wrong := range [][2]string{{"2*t + t", "2*t"}, {"-N*N; L", "N*N; L"}, {"X + D", "X - D"}, {"- 2*S - J", "- 2*S"}, {"half(r)", "2*r"}, {"R*N", "r*N"}} {
		w := func(s string) string { return strings.Replace(s, wrong[0], wrong[1], 1) }
		if window384(w(start384x), w(tangent384), w(double384x), w(add384x)) {
			t.Error("not noticed: ", wrong)
		}
	}
	one, half, z := big.NewInt(1), new(big.Int).Rsh(prime384, 1), big.NewInt(77)
	half.Add(half, one)
	x, y := scaled384(1, z, one, one)
	table := tableLines384().worked(prime384, map[string]*big.Int{"x": x, "y": y, "z": z})
	for j := 1; j < 64; j += 2 {
		if !at384(table[nameOf("x", j)], table[nameOf("n", j)], table["F"], 2, int64(j)) {
			t.Error("entry ", j)
		}
	}
	s := map[string]*big.Int{}
	row := func(names string, k ...int64) {
		for i, e := range strings.Fields(names) {
			s["x"+e], s["y"+e] = scaled384(k[i], one, half, half)
		}
	}
	row("T 0 1 2 3", 1000, -1, -20, 300, -7000)
	s = stepLines384("first").worked(prime384, s)
	row("0 1 2 3", -3, 50, -700, -90000)
	s = stepLines384("column").worked(prime384, s)
	s = stepLines384("end").worked(prime384, s)
	if !at384(s["xR"], s["yR"], s["W"], 1, 2*(2000+1+20-300+7000)+3-50+700+90000) {
		t.Error("the comb")
	}
}

// The entries of the comb are the sums of their teeth, here the first and the last of each table.
func TestComb384x(t *testing.T) {
	for place, first := range []int{202, 293, 98, 0} { // as in the proofs
		if !slices.ContainsFunc(combs384, func(c comb384) bool { return c.first == first && c.place == place }) {
			t.Error("the place of the table from ", first)
		}
	}
	for _, c := range combs384 {
		entries, top, rest := c.entries(), new(big.Int), new(big.Int)
		for u := range c.teeth - 1 {
			rest.SetBit(rest, c.first+c.spacing*u, 1)
		}
		top.SetBit(top, c.first+c.spacing*(c.teeth-1), 1)
		for i, k := range map[int]*big.Int{0: new(big.Int).Sub(top, rest), len(entries) - 1: new(big.Int).Add(top, rest)} {
			x, y := curve384.ScalarBaseMult(k.Bytes())
			X, Y := new(big.Int).Lsh(entries[i][0], 1), new(big.Int).Lsh(entries[i][1], 1)
			if Y.Sub(Y, delta384).Add(Y, big.NewInt(1)); X.Mod(X, prime384).Cmp(x) != 0 || Y.Mod(Y, prime384).Cmp(y) != 0 {
				t.Error(c, i)
			}
		}
	}
}

func TestLines384Refuse(t *testing.T) {
	lines := func(text string, bound ...string) func() {
		return func() {
			p := newLines()
			p.pin("a b s u r", 0, 48)
			p.given("a b", unbound)
			p.given("s", upToP)
			p.given("u", aboveH)
			p.run(text)
			p.split()
			p.place(240, 48)
			ranges384(p, []string{"a", "b", "u", "r"}[:4-len(bound)]...)
		}
	}
	for _, c := range []struct {
		why   string
		wrong func()
	}{
		{"the range of a", lines("r = s - a")},
		{"the range of a", lines("r = s + a")},
		{"the range of an operand", lines("r = 2*a")},
		{"the range of an operand", lines("r = a - s", "r")},
		{"the range of an operand", lines("r = a*b - a")},
		{"the range of an operand", lines("r = a*a - 2*b")},
		{"the range of an operand", lines("x = a + s; r = s - x")},
		{"the range of an operand", lines("r = a*u")},
		{"the range of u", lines("r = s - u")},
		{"needs another", lines("r = u - s")},
		{"a factor before", lines("r = 2*a*b")},
		{"a factor before", lines("r = -a*b - s")},
		{"no code", lines("r = a - 2*s")},
		{"no code", lines("r = a*a + a*b")},
		{"is added", lines("r = a*b - a*a")},
		{"needs another", lines("r = 2*u + u")},
		{"no code", lines("r = 2*half(s)")},
		{"a factor is a name", lines("r = a*half(b)")},
		{"stands alone", lines("r = half(s) + s")},
		{"stands alone", lines("r = s + half(s)")},
		{"the only call", lines("r = tight(s)")},
		{"only plain products", lines("W := -a*b; r = a*b + W")},
		{"only plain products", lines("W := a*a + s; r = a*b + W")},
		{"the range of an operand", lines("s = a - s")},
		{"the highest column", func() { tiled([]comb384{{0, 7, 14, 0}, {98, 8, 13, 2}, {202, 7, 13, 3}, {293, 7, 13, 1}}) }},
		{"no table", func() { tiled([]comb384{{0, 7, 14, 3}, {98, 8, 13, 2}, {202, 7, 13, 2}, {293, 7, 13, 1}}) }},
		{"an operand is overwritten", lines("W := a*a; V := b*b; x = a*b + W; r = a*b + V; r = r - x")},
		{"an operand is overwritten", func() {
			p := newLines()
			p.pin("a", 0, 48)
			p.given("a", upToP)
			p.same("b", "a")
			p.run("a = a*a; a = a*b")
			p.place(48, 48)
		}},
		{"is overwritten", func() {
			p := newLines()
			p.pin("a b", 0, 0)
			p.given("a", upToP)
			p.run("a = a*a; b = a*a")
			p.place(48, 48)
		}},
		{"too little stack", func() { takesStack("fastp384_base_adx", routineNamed("fastp384_base_adx").stack+1) }},
		{"read before", lines("r = a*x")},
		{"nothing reads", lines("x = a*b")},
		{"a factor is a name", lines("r = a*(b + s)")},
		{"a factor is a name", lines("r = a*(2*b)")},
		{"stay unbound", lines("r = a + s")},
		{"stay unbound", lines("r ~ s + s", "r")},
		{"is for sums", lines("r ~ a*b")},
		{"no lanes", lines("r, s = a*b, a*a")},
		{"no such word", lines("| r = a*b")},
		{"the teeth", func() { tiled([]comb384{{0, 7, 14, 3}, {98, 8, 13, 2}, {202, 7, 13, 0}, {294, 7, 13, 1}}) }},
		{"the teeth", func() { tiled([]comb384{{0, 7, 14, 3}, {98, 8, 13, 2}, {202, 7, 13, 0}, {293, 6, 13, 1}}) }},
		{"the order", func() {
			defer func(old []int) { orders["full384mul"] = old }(orders["full384mul"])
			o := append([]int{}, orders["full384mul"]...)
			o[0], o[len(o)-1] = o[len(o)-1], o[0]
			orders["full384mul"] = o
			f := x86File()
			f.begin("full384mul")
			(&writer384{f, map[string]func(){}, nil}).leaf(fusion{})
		}},
	} {
		refuses(t, c.why, c.wrong)
	}
}

func routines384x(f *file) {
	g := &writer384{f, map[string]func(){}, map[string]bool{}}
	base384x(g)
	times384x(g)
}

// The whole text, on scalars with extreme signs and digits, and around those that recode turns away.
func TestRoutines384x(t *testing.T) {
	n, num := curve384.Params().N, big.NewInt
	ones := new(big.Int).Sub(new(big.Int).Lsh(num(1), 383), num(1))
	part := func(d int64) *big.Int { return new(big.Int).Div(ones, num(d)) }
	onePath(t, routines384x, "fastp384_base_adx", ones, part(3), part(127), part(1<<13-1), part(1<<13+1), part(1<<14+1), new(big.Int).Lsh(num(1), 98))
	onePath(t, routines384x, "fastp384_times_adx", num(102), new(big.Int).Sub(n, num(102)), num(254), num(256), ones, part(63), part(65), part(4095))
	forgets(t, routines384x, "fastp384_base_adx", "digits")
	forgets(t, routines384x, "fastp384_times_adx", "table")
}

// worked gives the last values of all names modulo m. It goes by places, so that it also tests these and the order.
func (p *lines) worked(m *big.Int, given map[string]*big.Int) map[string]*big.Int {
	of := (*residue).where
	memory, result := map[where]*big.Int{}, map[string]*big.Int{}
	for _, l := range p.list {
		for _, s := range l.sum {
			for _, x := range []*residue{s.a, s.b} {
				if x != nil && x.by == nil && !slices.ContainsFunc(p.list[:slices.Index(p.list, l)], func(k *equation) bool { return of(k.to) == of(x) }) {
					memory[of(x)] = given[x.name]
				}
			}
		}
		sum := new(big.Int)
		for _, s := range l.sum {
			t := new(big.Int).Mul(big.NewInt(int64(s.c)), memory[of(s.a)])
			if s.b != nil {
				t.Mul(t, memory[of(s.b)])
			}
			sum.Add(sum, t)
		}
		if l.half {
			sum.Mul(sum, new(big.Int).Rsh(new(big.Int).Add(m, big.NewInt(1)), 1))
		}
		memory[of(l.to)] = sum.Mod(sum, m)
	}
	for name, x := range p.now {
		if result[name] = memory[of(x)]; x.by == nil && result[name] == nil {
			result[name] = given[name]
		}
	}
	return result
}
