package main

import (
	"crypto/elliptic"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
	"testing"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
)

var p521 = elliptic.P521().Params().P

// valuesOf works lines out as they are written, and gives the last value of each name.
func valuesOf(l *lines, given map[string]*big.Int) map[string]*big.Int {
	last := maps.Clone(given)
	workOut(l.source, p521, last, nil)
	return last
}

// times521xOf says whether the lines give [k]P for an odd k.
func times521xOf(k *big.Int, double, add string) bool {
	times := func(a ...*big.Int) *big.Int {
		x := big.NewInt(1)
		for _, y := range a {
			x.Mod(x.Mul(x, y), p521)
		}
		return x
	}
	x, y := elliptic.P521().ScalarBaseMult([]byte{77})
	z := new(big.Int).Rand(noise, p521)
	t := valuesOf(table521x(), map[string]*big.Int{"x": times(x, z, z), "y": times(y, z, z, z), "z": z})
	entry, at := map[int][2]*big.Int{}, func(s string, j int) *big.Int { return t[fmt.Sprint(s, j)] }
	for j, q := range pairs521x {
		r := valuesOf(level521x(), map[string]*big.Int{"xc": at("X", q[0]), "vc": at("V", q[0]), "xo": at("X", q[1]),
			"yo": at("Y", q[1]), "vo": at("V", q[1]), "l": at("l", j)})
		entry[q[0]+q[1]], entry[q[0]-q[1]] = [2]*big.Int{r["xp"], r["yp"]}, [2]*big.Int{r["xm"], r["ym"]}
		entry[q[1]] = [2]*big.Int{at("X", q[1]), at("Y", q[1])}
	}
	s, K := map[string]*big.Int{"F": t["F"], "z": big.NewInt(1)}, new(big.Int).SetBit(k, 522, 1)
	for i := 86; i >= 0; i-- {
		d := 2*int(new(big.Int).Rsh(K, uint(6*i+1)).Uint64()&63) - 63
		s["x"], s["y"] = entry[max(d, -d)][0], times(entry[max(d, -d)][1], big.NewInt(int64(1-2*oneIf(d < 0))))
		if i == 86 {
			s = valuesOf(state521x("x y F z", start521x), s)
			continue
		}
		for range 5 {
			s = valuesOf(state521x("nu T h Y Z", double), s)
		}
		s = valuesOf(state521x("nu T h Y Z x y", add), s)
	}
	x, y = elliptic.P521().ScalarMult(x, y, k.Bytes())
	z = times(s["Z"], s["F"])
	return times(x, z, z).Cmp(s["X"]) == 0 && times(y, z, z, z).Cmp(s["Y"]) == 0
}

func TestTimes521x(t *testing.T) {
	n := elliptic.P521().Params().N
	for _, k := range []*big.Int{big.NewInt(1), new(big.Int).Sub(n, big.NewInt(2)), new(big.Int).SetBit(new(big.Int).Rand(noise, n), 0, 1)} {
		if !times521xOf(k, double521x, add521x) {
			t.Error("not the multiple by", k)
		}
	}
	if times521xOf(big.NewInt(1), strings.Replace(double521x, "8*m", "4*m", 1), add521x) ||
		times521xOf(big.NewInt(1), double521x, strings.Replace(add521x, "27*r", "26*r", 1)) {
		t.Error("a wrong coefficient passes")
	}
}

// The opposite of an element comes out right and within bounds from limbs at their bounds.
func TestSigned521x(t *testing.T) {
	c := newX86(look521x, "times521signed")
	value := func() *big.Int {
		x := new(big.Int)
		for j := 8; j >= 0; j-- {
			x.Add(x.Lsh(x, 58), new(big.Int).SetUint64(c.vec[j%3][j/3]))
		}
		return x
	}
	for _, limb := range []uint64{0, most521x} {
		for minus := range uint64(2) {
			c.vec[0], c.vec[1], c.vec[2] = [4]uint64{limb, limb, limb}, [4]uint64{limb, limb, limb}, [4]uint64{limb, limb, limb}
			c.vec[11], c.vec[maskY.PhysicalIndex()] = [4]uint64{-minus, -minus, -minus, -minus}, [4]uint64(masks521x)
			want := value()
			c.run(func(string) {})
			want.Sub(want.Mul(want, big.NewInt(1-2*int64(minus))), value())
			if want.Mod(want, p521).Sign() != 0 || slices.Max(slices.Concat(c.vec[0][:3], c.vec[1][:3], c.vec[2][:3])) > most521x {
				t.Error("limbs of ", limb, ", sign ", minus)
			}
		}
	}
}

// runs521x runs the text for lines on limbs at random or at their bounds, without instruction number skip, and says
// whether all fixed places then hold what the lines mean, within bounds.
func runs521x(name string, l *lines, form int, largest bool, skip int) (ok bool) {
	defer func() { ok = ok && recover() == nil }() // a pointer is missing
	var text []*ir.Instruction
	f := x86File()
	f.follow = func(i *ir.Instruction) { text = append(text, i) }
	constantsOpen(f)
	write521x(f, name, l, slotsAt521x, form)
	f.flush()
	block, leaves := text, map[Op][]*ir.Instruction{}
	for _, parts := range leaves521x {
		text = nil
		woven(f, parts...)
		leaves[unitAt("open521"+strings.Join(parts, ""))] = text
	}
	const frame = 4096
	wideFrom := constantsFrom + 8*len(constants)
	c := &x86{reg: map[string]uint64{"SP": frame}, mem: make([]byte, wideFrom+8*len(wideConstants)+32)}
	for i, x := range slices.Concat(constants, wideConstants) {
		c.put(constantsFrom+8*i, x)
	}
	limits, given := newLimits521x(), map[string]*big.Int{}
	most := func(name string) uint64 {
		return map[bool]uint64{false: most521x, true: limits.above.Uint64()}[name == uncarried]
	}
	sum := func(limb func(j int) uint64) *big.Int {
		x := new(big.Int)
		for j := 8; j >= 0; j-- {
			x.Add(x.Lsh(x, 58), new(big.Int).SetUint64(limb(j)))
		}
		return x.Mod(x, p521)
	}
	factor := func(at, k, lane int) int { return frame + at + 32*k + 8*lane }
	for name, at := range l.fixed {
		if x := l.first(name); x != nil {
			var limb [9]uint64
			for j := range limb {
				if limb[j] = most(name); !largest {
					limb[j] = noise.Uint64() % most521x
				}
				if at != nothing {
					c.put(frame+at+8*limb521(j), limb[j])
				}
			}
			for k := range len(karatsuba) * oneIf(l.fixed["*"+name] > 0) {
				for lane := range 3 {
					for _, third := range karatsuba[k] {
						to := factor(l.fixed["*"+name], k, lane)
						c.put(to, c.at(to)+limb[third+3*lane]<<movedUp)
					}
				}
			}
			given[name] = sum(func(j int) uint64 { return limb[j] })
		}
	}
	var run func(text []*ir.Instruction)
	run = func(text []*ir.Instruction) {
		for _, i := range text {
			args := slices.Clone(i.Operands)
			for k, x := range args {
				if m, ok := x.(Mem); ok && m.Symbol.Name == "Lwide" {
					args[k] = Mem{Disp: wideFrom + m.Disp}
				}
			}
			if skip--; skip == -1 {
				continue
			}
			switch {
			case i.Opcode == "CALL":
				c.reg["SP"] -= 8
				run(leaves[args[0]])
				c.reg["SP"] += 8
			case i.Opcode[0] == 'V':
				c.vector(i.Opcode, args)
			default:
				c.scalar(i.Opcode, args)
			}
		}
	}
	run(block)
	ok = true
	for name, want := range valuesOf(l, given) {
		x := l.now[name]
		if !x.pinned || x.by == nil {
			continue
		}
		limb := func(j int) uint64 { return c.at(frame + x.at + 8*limb521(j)) }
		if at := l.fixed["*"+name]; at > 0 {
			plain := limb
			limb = func(j int) uint64 { return c.at(factor(at, 3+j%3, j/3)) >> movedUp }
			for k, thirds := range karatsuba[:3] {
				for lane := range 3 {
					ok = ok && c.at(factor(at, k, lane)) == (limb(thirds[0]+3*lane)+limb(thirds[1]+3*lane))<<movedUp
				}
			}
			ok = ok && (x.at == nothing || sum(plain).Cmp(want) == 0)
		}
		for j := range 9 {
			ok = ok && limb(j) <= most(name)
		}
		ok = ok && sum(limb).Cmp(want) == 0
	}
	return ok
}

func TestText521x(t *testing.T) {
	double := func() *lines { return state521x("nu T h Y Z", double521x) }
	for name, u := range map[string]struct {
		l    func() *lines
		form int
	}{"times521table": {table521x, short521x}, "times521level": {level521x, called521x}, "times521double": {double, inline521x},
		"times521start": {func() *lines { return state521x("x y F z", start521x) }, short521x},
		"times521add":   {func() *lines { return state521x("nu T h Y Z x y", add521x) }, inline521x}} {
		for _, largest := range []bool{false, true} {
			if !runs521x(name, u.l(), u.form, largest, nothing) {
				t.Error("the text of", name, "is not that of the lines")
			}
		}
	}
	for skip := 0; skip < 1700; skip += 97 {
		if runs521x("times521double", double(), inline521x, false, skip) && runs521x("times521double", double(), inline521x, true, skip) {
			t.Error("instruction", skip, "is not missed")
		}
	}
}

// A wrong range, place or order stops the generator.
func TestOpen521xRefuses(t *testing.T) {
	write := func(text string) func() {
		return func() { write521x(x86File(), "", state521x("nu T h Y Z", text), slotsAt521x, called521x) }
	}
	swapped := func(i, j int) func() {
		return func() {
			order := orders["times521double"]
			order[i], order[j] = order[j], order[i]
			defer func() { order[i], order[j] = order[j], order[i] }()
			write521x(x86File(), "times521double", state521x("nu T h Y Z", double521x), slotsAt521x, inline521x)
		}
	}
	for want, run := range map[string]func(){
		"too large": write("h = 4*Y*Y"), "too large to be carried": write("h = 2*Y*Y - T - T"), "fixed place": write("h := Y*Y"),
		"range of a fixed place": write("T = Y*Y"), "not carried": write("h = T*Y"), "no place": write("h = Z + Y"),
		"not for this field": write("h = half(Y)"), "for this field": write("t ~ Y + nu; h = t*t"), "stands first": write("h = Y + Y*Y"), "is wrong": swapped(0, 1), "order of": swapped(4, 5),
	} {
		func() {
			defer func() {
				if got := fmt.Sprint(recover()); !strings.Contains(got, want) {
					t.Errorf("%s: %s", want, got)
				}
			}()
			run()
		}()
	}
}

// The whole text, on scalars with extreme digits.
func TestRoutine521x(t *testing.T) {
	ones := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 520), big.NewInt(1))
	part := func(d int64) *big.Int { return new(big.Int).Div(ones, big.NewInt(d)) }
	onePath(t, times521x, "fastp521_times_adx", ones, part(63), part(65), part(4095))
	forgets(t, times521x, "fastp521_times_adx", "table")
}
