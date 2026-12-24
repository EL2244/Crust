package main

import (
	"crypto/elliptic"
	"fmt"
	"maps"
	"math/big"
	"regexp"
	"slices"
	"strings"
	"sync"
	"testing"
)

var sveText = sync.OnceValue(func() string {
	f := &file{print: printA64}
	times384SVE(f)
	return f.String()
})

// sveRunner has the constants in its memory, and returns their end.
func sveRunner(text string) (*runner, int64) {
	m, at := newRunner(text), int64(poolAt)
	m.data = map[string]int64{"Ltimes384s_pool": at}
	for _, line := range regexp.MustCompile("\\.(byte|quad) (.*)|(Ltimes384s_list.):").FindAllStringSubmatch(text, -1) {
		if line[3] != "" {
			m.data[line[3]] = at
			continue
		}
		for _, word := range strings.Split(line[2], ", ") {
			x, _ := new(big.Int).SetString(word, 0)
			m.write(at, large(x), 1+7*oneIf(line[1] == "quad"))
			at += int64(1 + 7*oneIf(line[1] == "quad"))
		}
	}
	return m, at
}

// sveRows follows the rows that form sums on unknown limbs. Each has the value that its fields name, each carried sum is
// as narrow as a product, and each product finds its operands in the ranges of the leaf, which sveLeaf follows.
func sveRows(text string) {
	m, end := sveRunner(text)
	m.twoLanes, m.writes = true, func(at int64) bool { return memoryAt <= at && at < memoryAt+sveFrame-sveSigns }
	limbs := func(at int64, r extent, fill bool) *form {
		x := zero
		for k := range 8 {
			if fill {
				m.write(memoryAt+at+int64(8*k), anyIn(r), 8)
			}
			limb := m.read(memoryAt+at+int64(8*k), 8).signed(64)
			limb.within(r)
			x = x.add(limb.shl(48 * k))
		}
		return x
	}
	for i, given := range sveGiven {
		for at, r := range given {
			limbs(int64(at), r, true)
		}
		row := m.data[fmt.Sprint("Ltimes384s_list", i)]
		m.set("x28", octets(small(memoryAt), 8))
		m.set("x30", octets(zero, 8))
		m.pc = m.label("Ltimes384s_run")
		m.run("Ltimes384s_row")
		for word := func(k int64) uint64 { return m.read(row+8*k, 8).lo.Uint64() }; word(0) != 0; {
			if w := word(0); w&1 == 1 {
				term := func(place, times int) *form {
					return limbs(int64(w>>place&4095*8), leafB, false).mul(small(int64(w) << (52 - times) >> 52))
				}
				sum := term(16, 40).add(term(28, 52))
				m.set("x27", octets(small(row), 8))
				m.run("Ltimes384s_row")
				congruent(shapes[2].prime(), limbs(int64(w>>4&4095*8), []extent{leafB, sve384.fresh}[w>>1&1], false), sum)
				row += 8
				continue
			}
			for k := range int64(3) {
				for j, r := range []extent{leafA, leafB, leafC} {
					limbs(int64(word(k)>>(16*j+16)&65535), r, false)
				}
			}
			for k := range int64(3) {
				limbs(int64(word(k)&65535), sve384.fresh, true)
			}
			row += 24
		}
	}
	last := 4*int64(m.label("Ltimes384s_limb")) + 8*(end-8-m.data["Ltimes384s_list0"]) + 512
	require(last < 4*int64(m.label("Ltimes384s_pool"))+4096, "requests pass the end of the text by a page")
}

// sveRun follows the whole routine on numbers, with P at a random scale, and returns the trace.
func sveRun(text string, k *big.Int) []int64 {
	curve := elliptic.P384()
	p := curve.Params().P
	m, _ := sveRunner(text)
	x, y := curve.ScalarBaseMult(new(big.Int).Rand(random, curve.Params().N).Bytes())
	z := large(new(big.Int).Rand(random, p))
	reduced := func(x *form) *form { return large(new(big.Int).Mod(x.lo, p)) }
	for i, v := range []*form{large(k), reduced(large(x).mul(z).mul(z)), reduced(large(y).mul(z).mul(z).mul(z)), z} {
		m.write(memoryAt+int64(144+48*i), v, 48)
	}
	for _, r := range append(xs(19, 11), keptVectors...) {
		m.set(r, octets(zero, 8))
	}
	for r, v := range map[string]int64{"x0": memoryAt, "x1": memoryAt + 144, "x2": memoryAt + 192, "sp": stackAt, "x30": int64(m.label("Ltimes384s_pool"))} {
		m.set(r, octets(small(v), 8))
	}
	stack := int64(stackOf("Lfastp384_core_mul_sve2_int"))
	m.writes = func(at int64) bool { return stackAt-stack <= at && at < stackAt || memoryAt <= at && at < memoryAt+144 }
	for range regexp.MustCompile("quad \\S+, \\S+, ").FindAllString(text, -1) { // the leaf gets what sveLeaf follows
		m.run("Ltimes384s_three")
		for i := range 96 {
			at := fixedValue(m.read(fixedValue(m.get("x28"))+svePlaces+int64(i/8*8), 8))
			if r := []extent{{}, leafA, leafB, leafC}[i/8%4]; r.lo != nil {
				m.read(at+int64(i%8*8), 8).signed(64).within(r)
			}
		}
	}
	m.run("Ltimes384s_pool")
	x, y = curve.ScalarMult(x, y, k.Bytes())
	z = m.read(memoryAt+96, 48)
	require(!divides(p, z), "Z is zero")
	congruent(p, m.read(memoryAt, 48), large(x).mul(z).mul(z))
	congruent(p, m.read(memoryAt+48, 48), large(y).mul(z).mul(z).mul(z))
	return m.trace
}

// sveAlike stops unless all scalars run the same lines on the same addresses.
func sveAlike(text string, scalars ...*big.Int) {
	first := sveRun(text, scalars[0])
	for _, k := range scalars[1:] {
		require(slices.Equal(first, sveRun(text, k)), "another trace")
	}
}

// sveStep follows a doubling, or the seam with either sign, on unknown limbs. The state stays in its ranges, and has
// the values of the lines in svetimes.go.
func sveStep(text string, seam bool, minus int64, wider int) {
	m, p, c := newRunner(text), shapes[2].prime(), newChain("", pace{})
	const state, entry = memoryAt + sveState, memoryAt + sveEntries
	m.forgets, m.twoLanes, m.writes = p, true, func(at int64) bool { return memoryAt <= at && at < memoryAt+sveTable }
	for r, v := range map[string]int64{"x0": state, "x1": entry, "x3": 1, "x27": memoryAt - 1, "x28": memoryAt} {
		m.set(r, octets(small(v), 8))
	}
	m.write(memoryAt-1, small(-minus), 1)
	read := func(base int64, r shelf, lane int, e extent) *form {
		x := zero
		for k := range 8 {
			limb := m.read(base+int64(r.at+r.step*k+8*lane), 8).signed(64)
			limb.within(e)
			x = x.add(limb.shl(48 * k))
		}
		return large(x.sample(p))
	}
	fill := func(base int64, r shelf, lane int, e extent) *form {
		for k := range 8 {
			m.write(base+int64(r.at+r.step*k+8*lane), anyIn(e.up(wider)), 8)
		}
		return read(base, r, lane, e.up(wider))
	}
	v := map[string]*big.Int{"n": fill(state, c.tn, 1, wideN).lo, "t": fill(state, c.tn, 0, wideN).lo}
	v["W"], v["z"] = fill(state, c.W, 0, wideW).lo, fill(state, c.z, 0, sve384.fresh).lo
	_, v["m"] = fill(state, c.m, 0, wideM), fill(state, c.m, 1, wideM).lo
	xe, ne := fill(entry, shelf{step: 16}, 0, entryRange), fill(entry, shelf{step: 16}, 1, entryRange)
	for k := range 8 {
		ne = ne.add(small(minus).shl(48 * k))
	}
	v["X"], v["N"] = xe.lo, ne.lo
	if m.pc = m.label("Ltimes384s_double"); seam {
		m.pc = m.label("Ltimes384s_seam")
		m.run("Ltimes384s_end")
		workOut(formulas(pairsSeam), p, v, nil)
	} else {
		m.run("Ltimes384s_seam")
		workOut(formulas(pairsDouble), p, v, nil)
	}
	congruent(p, read(state, c.tn, 1, wideN), large(v["n"]))
	congruent(p, read(state, c.tn, 0, wideN), large(v["t"]))
	congruent(p, read(state, c.m, 1, wideM), large(v["m"]))
	congruent(p, read(state, c.W, 0, wideW), large(v["W"]))
	congruent(p, read(state, c.z, 0, sve384.fresh), large(v["z"]))
	read(state, c.m, 0, wideM)
}

// sveLeaf follows three products on unknown limbs, and sveJoin the last step on numbers next to 0 and 2^384.
func sveLeaf(text string, wider int) {
	m, p, want := newRunner(text), shapes[2].prime(), [3]*form{}
	m.twoLanes, m.writes = true, func(at int64) bool { return memoryAt <= at && at < memoryAt+sveScratch || at >= 2*memoryAt }
	m.set("x28", octets(small(memoryAt), 8))
	element := func(i int, r extent, fill bool) *form {
		x := zero
		for k := range 8 {
			if fill {
				m.write(int64(2*memoryAt+64*i+8*k), anyIn(r), 8)
			}
			limb := m.read(int64(2*memoryAt+64*i+8*k), 8).signed(64)
			limb.within(r)
			x = x.add(limb.shl(48 * k))
		}
		return x
	}
	for i := range 12 {
		m.write(int64(memoryAt+svePlaces+8*i), small(int64(2*memoryAt+64*i)), 8)
	}
	for k := range want {
		want[k] = element(4*k+1, leafA.up(wider), true).mul(element(4*k+2, leafB, true)).add(element(4*k+3, leafC, true))
	}
	m.pc = m.label("Ltimes384s_three")
	m.run("Ltimes384s_row")
	for k, x := range want {
		congruent(p, element(4*k, sve384.fresh, false), x)
	}
}

func sveJoin(text string) {
	for _, top := range []int64{-1 << 44, -1, 0, 1<<48 - 1, 1 << 48, 17 << 44} {
		for _, low := range []int64{-1 << 44, -1, 0, 5, 1<<48 - 1, 17 << 44} {
			m, x, middle := newRunner(text), small(top).shl(336).add(small(low)), low*int64(oneIf(low == top))
			m.writes = func(at int64) bool { return 0 <= at && at < 48 }
			for k := 1; k < 7; k++ {
				m.write(memoryAt+int64(8*k), small(middle), 8)
				x = x.add(small(middle).shl(48 * k))
			}
			m.write(memoryAt, small(low), 8)
			m.write(memoryAt+56, small(top), 8)
			for r, v := range map[string]int64{"x0": 0, "x1": memoryAt, "x3": 1} {
				m.set(r, octets(small(v), 8))
			}
			m.pc = m.label("Ltimes384s_join")
			m.next("add", "sp")
			congruent(shapes[2].prime(), m.read(0, 48), x)
		}
	}
}

// pairsOnCurve works lines out on R = 5G at a random z, and stops unless the state is that of the multiple, tangent included.
func pairsOnCurve(text string, multiple int64) {
	curve := elliptic.P384()
	p := curve.Params().P
	v := map[string]*big.Int{"z": new(big.Int).Rand(random, p), "t": new(big.Int).Rand(random, p)}
	const state = "zz = z*z; xz = x*zz; yz = y*zz; m = 3*xz; n = -2*yz*z; L = 3*xz*xz - 3*zz*zz; W = 2*L - n*n + t*t"
	v["x"], v["y"] = curve.ScalarBaseMult([]byte{5})
	workOut(formulas(state), p, v, nil)
	v["x"], v["y"] = curve.ScalarBaseMult([]byte{3})
	workOut(formulas("X = 3*x; N = 18*y;"+text), p, v, nil)
	want := maps.Clone(v)
	want["x"], want["y"] = curve.ScalarBaseMult(new(big.Int).Mod(big.NewInt(multiple), curve.Params().N).Bytes())
	workOut(formulas(state), p, want, nil)
	for _, name := range []string{"m", "n", "W"} {
		require(v["z"].Sign() != 0 && v[name].Cmp(want[name]) == 0, "another point")
	}
}

func TestPairsOnCurve(t *testing.T) {
	pairsOnCurve(pairsDouble, 10)
	pairsOnCurve(pairsSeam, 3-10)
	stops(t, map[string]func(){
		"double": func() { pairsOnCurve(strings.Replace(pairsDouble, "8*G", "4*G", 1), 10) },
		"seam":   func() { pairsOnCurve(strings.Replace(pairsSeam, "D + J", "D - J", 1), 3-10) },
	})
}

// TestOddMultiples computes the program of the table on numbers.
func TestOddMultiples(t *testing.T) {
	curve, g, value := elliptic.P384(), new(listing), map[*entrant]*form{}
	p := curve.Params().P
	z := large(new(big.Int).Rand(random, p))
	for _, v := range []*form{large(curve.Params().Gx).mul(z).mul(z), large(curve.Params().Gy).mul(z).mul(z).mul(z), z} {
		value[g.given("", 0, sve384.fresh)[0].entrant] = v
	}
	oddMultiples(g, blend{{g.values[0], 1}}, blend{{g.values[1], 1}}, blend{{g.values[2], 1}})
	of := func(s blend) *form {
		x := zero
		for _, v := range s {
			x = x.add(value[v.entrant].mul(small(int64(v.times))))
		}
		return x
	}
	table := map[int]*form{}
	for _, v := range g.values[3:] {
		if value[v] = large(new(big.Int).Mod(of(v.a).mul(of(v.b)).add(of(v.c)).lo, p)); v.base != "" {
			table[v.at] = value[v]
		}
	}
	f := value[g.values[len(g.values)-1]]
	for j := 1; j < 64; j += 2 {
		x, y := curve.ScalarBaseMult([]byte{byte(j)})
		congruent(p, table[64*(j-1)], large(y).shl(1).mul(f).mul(f).mul(f))
		congruent(p, table[64*j], large(x).mul(f).mul(f))
	}
}

func TestTimesSVE(t *testing.T) {
	n := elliptic.P384().Params().N
	sveAlike(sveText(), big.NewInt(1), big.NewInt(exceptional384), new(big.Int).Sub(n, big.NewInt(exceptional384)), new(big.Int).Sub(n, power(0)), new(big.Int).Rand(random, n))
	shapes[2].fresh(func(shape) {
		sveStep(sveText(), false, 0, 0)
		sveStep(sveText(), true, 0, 0)
		sveStep(sveText(), true, 1, 0)
	})
	sveLeaf(sveText(), 0)
	sveRows(sveText())
	sveJoin(sveText())
}

func TestTimesSVERefuses(t *testing.T) {
	changed := func(label, from, to string) string {
		before, after, _ := strings.Cut(sveText(), "\n"+label+":")
		require(strings.Contains(after, from), "no "+from)
		return before + "\n" + label + ":" + strings.Replace(after, from, to, 1)
	}
	step := func(text string, seam bool, wider int) func() {
		return func() { shapes[2].fresh(func(shape) { sveStep(text, seam, 1, wider) }) }
	}
	whole := func(text string) func() { return func() { sveRun(text, big.NewInt(exceptional384)) } }
	with := func(r *extent, e extent, write func(*chainSVE)) func() {
		return func() {
			defer func(old extent) { *r = old }(*r)
			*r = e
			write(newChain("", pace{}))
		}
	}
	stops(t, map[string]func(){
		"coefficient": step(changed("Ltimes384s_double", ".2d, #2 ", ".2d, #1 "), false, 0),
		"sign":        step(changed("Ltimes384s_seam", "ld1r", "hint"), true, 0),
		"nine":        step(changed("Ltimes384s_seam", "neg v", "mov v"), true, 0),
		"wide double": step(sveText(), false, 2),
		"wide seam":   step(sveText(), true, 2),
		"exception":   whole(changed("Lfastp384_core_mul_sve2_int", "#204", "#0")),
		"digits":      whole(changed("Ltimes384s_pool", ".byte 11", ".byte 10")),
		"table":       whole(changed("Ltimes384s_limb", "add x1, x1, #8", "add x1, x1, #16")),
		"uncarried":   whole(changed("Ltimes384s_row", "tbz x4, #1", "tbnz x4, #0")),
		"start":       whole(changed("Ltimes384s_list1", ".quad 0x1e6", ".quad 0x1e5")),
		"end":         whole(changed("Ltimes384s_end", "#108", "#54")),
		"branch": func() { // right for both scalars, but the parity decides a jump
			sveAlike(changed("Ltimes384s_cut", "\n", "\n\tcbnz x16, Lodd\n\thint #0\nLodd:\n"), big.NewInt(1), big.NewInt(2))
		},
		"request": whole(changed("Ltimes384s_cut", "\n", "\n\tprfm pldl2keep, [sp, x4]\n")),
		"no order": func() {
			defer func(old []string) { searched = old }(searched)
			searched = []string{"lost"}
			(&plan{order: "lost"}).ordered(nil)
		},
		"stack":     func() { openFrame(&file{print: printA64}, "Lfastp384_core_mul_sve2_int", sveFrame+4096) },
		"no carry":  func() { sveRows(changed("Ltimes384s_row", "tbz x4, #1,", "tbz x4, #2,")) },
		"carry":     func() { sveRows(changed("Ltimes384s_row", "sshr v5.2d, v1.2d, #48", "sshr v5.2d, v1.2d, #44")) },
		"no room":   func() { g := new(listing); g.given("{d}", 0, leafA); g.write(&file{print: printA64}, "{d}", 64) },
		"wide leaf": func() { sveLeaf(sveText(), 1) },
		"join":      func() { sveJoin(changed("Ltimes384s_join", "adds x5, x5, x12", "adds x5, x5, xzr")) },
		"below":     func() { sveJoin(changed("Ltimes384s_join", "\n", "\n\tstur xzr, [x0, #-8]\n")) },
		"room":      func() { g := new(listing); g.given("{d}", 64, leafA); g.write(&file{print: printA64}, "{d}", 64) },
		"stale": func() {
			c := newChain("", pace{})
			z := c.z.word(0, sve384.fresh)
			c.z.set("x", []*planned{z(0), c.words.number(1)})
			z(1)
		},
		"narrow n": with(&wideN, units(-32, 32), (*chainSVE).double),
		"wide n":   with(&wideN, units(-80, 80), (*chainSVE).double),
		"narrow J": with(&wideJ, sve384.fresh, (*chainSVE).seam),
		"order": func() {
			c := newChain("seam384", pace{})
			c.double()
			c.write(&file{print: printA64})
		},
		"group":  func() { oneException384(elliptic.P256().Params().N.Bits()) },
		"turn":   func() { newChain("", pace{}).begin(strings.Replace(pairsDouble, "scalar: G = g*g", "", 1)) },
		"two":    func() { g := new(listing); g.run("a = _2*_3 + _4*_5") },
		"none":   func() { g := new(listing); g.run("a = _2") },
		"nested": func() { g := new(listing); g.run("a = _2*(_3*_4)") },
		"name":   func() { g := new(listing); g.run("a = _2*b") },
		"left":   func() { g := new(listing); g.into("a", "{n}", 0); g.write(&file{print: printA64}, "{d}", 0) },
		"factor": func() { g := new(listing); g.mul(g.number(1), g.given("{d}", 0, sve384.fresh).by(486)) },
	})
}
