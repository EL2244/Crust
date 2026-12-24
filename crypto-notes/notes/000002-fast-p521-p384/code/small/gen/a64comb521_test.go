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

// rowsOf gives the points that the digits of k select, by column and set, from the rule in a64comb.go.
func rowsOf(c *a64Comb, k *big.Int) (rows [16][4][2]*big.Int) {
	odd, flip := new(big.Int).Set(k), k.Bit(0) == 0
	if flip {
		odd.Sub(c.curve.Params().N, k)
	}
	odd.SetBit(odd, c.digits(), 1)
	for s, set := range c.sets {
		for j := range set.columns {
			e := new(big.Int)
			for u := range set.teeth {
				at := set.lowest + set.columns*u + j
				e.Add(e, new(big.Int).Lsh(big.NewInt(int64(2*odd.Bit(at+1))-1), uint(set.lowest+set.columns*u)))
			}
			x, y := c.curve.ScalarBaseMult(e.Bytes())
			if e.Sign() < 0 != flip {
				y.Sub(c.curve.Params().P, y)
			}
			rows[j][s] = [2]*big.Int{x, y}
		}
	}
	return rows
}

func (s residues) take(row [4][2]*big.Int) {
	for i := range 8 {
		if x := row[i/2][i%2]; x != nil {
			s[fmt.Sprintf("%c%d", "xy"[i%2], i/2)] = x
		}
	}
}

// combRight says whether the texts give [k]G, for scalars at the ends and one in between.
func combRight(c *a64Comb, texts [3]string, few bool) bool {
	n, p := c.curve.Params().N, c.curve.Params().P
	scalars := []*big.Int{new(big.Int).Div(n, big.NewInt(7))}
	for i := int64(1); i < 40 && !few; i++ {
		scalars = append(scalars, big.NewInt(i), new(big.Int).Sub(n, big.NewInt(i)), new(big.Int).Lsh(big.NewInt(i), 512))
	}
	for _, k := range scalars {
		rows, s := rowsOf(c, k), residues{"one": big.NewInt(1)}
		for j := 15; j >= 0; j-- {
			s.take(rows[j])
			s.run(texts[oneIf(j < 15)])
		}
		s.run(texts[2])
		x, y := c.curve.ScalarBaseMult(k.Bytes())
		zz := new(big.Int).Mul(s["Z"], s["Z"])
		x.Mul(x, zz).Mod(x, p)
		y.Mul(y, zz.Mul(zz, s["Z"])).Mod(y, p)
		if s["Z"].Sign() == 0 || x.Cmp(s["X"]) != 0 || y.Cmp(s["Y"]) != 0 {
			return false
		}
	}
	return true
}

func TestComb521(t *testing.T) {
	texts := [3]string{first521, column521, last521}
	if !combRight(comb521(), texts, false) {
		t.Fatal("wrong point")
	}
	for n, text := range texts { // each sign and each coefficient matters
		for _, at := range regexp.MustCompile(" [+-] |[ (][1-9]\\*").FindAllStringIndex(text, -1) {
			wrong, word := texts, text[at[0]:at[1]]
			wrong[n] = text[:at[0]] + map[bool]string{true: strings.NewReplacer("+", "-", "-", "+").Replace(word), false: word[:1] + "5*"}[word[2] == ' '] + text[at[1]:]
			if combRight(comb521(), wrong, true) {
				t.Errorf("text %d passes with a change at %q", n, text[max(0, at[0]-12):at[1]])
			}
		}
	}
}

const poolAt, tablesAt = 1 << 24, 1 << 25

// written521 is the text of the two routines on P-521, which is quicker to read than all.
func written521() string { return written521From(written()) }

func written521From(text string) string {
	end := strings.Index(text, "\nLtimes521_pool:")
	return text[strings.Index(text, "\nLfastp521_core_base_a64_v2_large_from:") : end+strings.Index(text[end:], "\t.text")]
}

// replaced changes the first from behind the label.
func replaced(text, label, from, to string) string {
	before, after, _ := strings.Cut(text, "\n"+label+":")
	if !strings.Contains(after, from) {
		return text // which goes through, and so fails the test
	}
	return before + "\n" + label + ":" + strings.Replace(after, from, to, 1)
}

// combRunner has the data of the text in its memory.
func combRunner(text string) *runner {
	_, data, _ := strings.Cut(text, "\nLcomb521_pool:")
	data, _, _ = strings.Cut(data, "\t.text")
	text = strings.ReplaceAll(text, "address x27, Lcomb521_pool", fmt.Sprint("mov x27, #", poolAt))
	for s := range 4 {
		text = strings.ReplaceAll(text, fmt.Sprint("address x4, Lcomb521_table", s), fmt.Sprint("mov x4, #", tablesAt+s<<16))
	}
	m := newRunner(text)
	for s, part := range strings.Split(data, "Lcomb521_table") {
		at := int64([]int{tablesAt + (s-1)<<16, poolAt}[oneIf(s == 0)])
		for _, word := range regexp.MustCompile("0x[0-9a-f]+").FindAllString(part, -1) {
			x, _ := new(big.Int).SetString(word, 0)
			m.write(at, large(x), 8)
			at += 8
		}
	}
	m.set("sp", octets(small(stackAt), 8))
	m.writes = func(at int64) bool {
		return stackAt-160-int64(comb521().frame()) <= at && at < stackAt || memoryAt <= at && at < memoryAt+216
	}
	for r := range 32 {
		m.set(v16(r), slices.Concat(octets(anyIn(below(64)), 8), octets(anyIn(below(64)), 8)))
	}
	for _, r := range xs(0, 31) {
		m.set(r, octets(anyIn(below(64)), 8))
	}
	m.set("x0", octets(small(memoryAt), 8))
	m.set("x1", octets(small(memoryAt+256), 8))
	m.pc = m.label("Lfastp521_core_base_a64_v2_large")
	return m
}

func scalarRunner(text string, k *big.Int) *runner {
	m := combRunner(text)
	for i := range 9 {
		m.write(int64(memoryAt+256+8*i), large(k).bits(64*i, 64*i+64), 8)
	}
	for at := int64(1); at <= int64(comb521().frame())+160; at++ { // what the stack held
		m.write(stackAt-at, small(at&255), 1)
	}
	return m
}

// wholeComb521 follows the text on a scalar, checks the result, and returns the lines run and the addresses used.
func wholeComb521(text string, k *big.Int) (trace []int64) {
	m, c := scalarRunner(text, k), elliptic.P521()
	writes := m.writes
	for m.pc != m.label("Lcomb521_end") {
		o := m.lines[m.pc]
		if trace = append(trace, int64(m.pc)); strings.HasPrefix(o[0], "ld") || strings.HasPrefix(o[0], "st") {
			trace = append(trace, fixedValue(m.get(o[2+oneIf(o[0][2] == 'p')])))
		}
		m.writes = func(at int64) bool { // the slots of keep only by their own stores, which straightComb521 knows
			slot := stackAt - 160 - at
			return writes(at) && (slot <= 0 || slot > 32 || o[0] == "str" && o[1][0] == 'x' && o[2] == "x28" && integer(o[3])%8 == 0)
		}
		m.pc++
		m.step(o[0], o[1:])
	}
	var r [3]*form
	for e := range r {
		r[e] = zero
		for i := range 9 {
			r[e] = r[e].add(m.read(int64(memoryAt+72*e+8*i), 8).bits(0, 64).shl(58 * i))
		}
	}
	x, y := c.ScalarBaseMult(k.Bytes())
	congruent(c.Params().P, r[0], large(x).mul(r[2]).mul(r[2]))
	congruent(c.Params().P, r[1], large(y).mul(r[2]).mul(r[2]).mul(r[2]))
	require(!divides(c.Params().P, r[2]), "Z is zero")
	return trace
}

// alike521 compares the traces of an odd scalar, of the same with the other bits flipped, and of an even one.
func alike521(trace func(k *big.Int) []int64) {
	k := new(big.Int).Div(elliptic.P521().Params().N, big.NewInt(7))
	first := trace(k.SetBit(k, 0, 1))
	flipped := new(big.Int).Xor(k, below(520).hi)
	for _, other := range []*big.Int{flipped.SetBit(flipped, 0, 1), k.SetBit(k, 0, 0)} {
		require(slices.Equal(first, trace(other)), "another trace")
	}
}

func alikeComb521(text string) {
	alike521(func(k *big.Int) []int64 { return wholeComb521(text, k) })
}

// straightComb521 reads the text line by line, and keeps the registers that are public: those made from such by add, sub
// and mov, or loaded from the slots of keep. Addresses are one of them and a number, and conditional branches are cbnz
// on one of them. Calls, returns and labels have fixed sets of public registers.
func straightComb521(text string) {
	m, public := newRunner(text), []string{}
	const symbol = "Lfastp521_core_base_a64_v2_large"
	_, body, _ := strings.Cut(text, symbol+":")
	body, _, _ = strings.Cut(regexp.MustCompile("(?s)/\\*.*?\\*/").ReplaceAllString(body, ""), symbol+"_to:")
	require(!regexp.MustCompile(";|\\.inst|\\.word|\\.long|\\.quad|\\.byte").MatchString(body), "hidden instructions")
	at := func(label string) []string {
		for start, registers := range map[string]string{symbol: "x0 x1", "Lcomb521_column": "x1 x3 x28", "Lcomb521_end": "",
			"Lcomb521_look": "x1 x4 x6 x27 x28", "Lcomb521_piece": "x1 x3 x4 x5 x6 x27 x28", "Lleaf521": "x0 x2 x4 x5 x6 x28"} {
			if strings.HasPrefix(label, start) {
				return strings.Fields(registers + " sp")
			}
		}
		panic("no rule for " + label)
	}
	has := func(registers ...string) bool {
		return !slices.ContainsFunc(registers, func(r string) bool { return r[0] != '#' && r != "lsl" && !slices.Contains(public, r) })
	}
	labels, kept, entry, falls := map[int]string{}, []string{fmt.Sprint("#", combKept), fmt.Sprint("#", combKept+8), fmt.Sprint("#", combKept+16)}, "", false
	for label, n := range m.labels {
		if !strings.HasSuffix(label, "_from") {
			labels[n] = label
		}
	}
	for n := m.label(symbol); n < m.label(symbol+"_to"); n++ {
		o := m.lines[n]
		if label := labels[n]; label != "" {
			require(!falls || has(at(label)...), "a secret at "+label)
			if public = at(label); !falls {
				entry = label
			}
		}
		falls = o[0] != "b" && o[0] != "ret"
		require(entry == "Lcomb521_end" || o[0] == "stp" && entry == symbol || !slices.ContainsFunc(o, func(r string) bool { return r[1:] == "30" && r[0] != 'q' && r[0] != '#' }), "x30 is touched")
		end, made := slices.IndexFunc(o, func(s string) bool { return s[0] == ']' }), false
		switch {
		case o[0] == "hint" || o[0] == "text":
			continue
		case o[0] == "ret":
			require(len(o) == 1, "a return by another register")
			require(entry == "Lcomb521_end" || has(at(entry)...), "a secret at a return")
			continue
		case o[0] == "b" || o[0] == "bl" || o[0] == "cbnz":
			require(has(at(o[len(o)-1])...) && has(o[1:len(o)-1]...), "a secret at a branch")
			if o[0] == "bl" {
				public = at(o[1])
			}
			continue
		case end > 0:
			base := 2 + oneIf(o[0][2] == 'p')
			require(slices.Contains(strings.Fields("ldr ldp ldur str stp stur"), o[0]) && has(o[base:end]...) && has(o[end+1:]...) &&
				(end == base+1 || o[base+1][0] == '#'), "a secret address")
			if slot := o[base] == "x28" && slices.Contains(kept, o[end-1]); o[0][0] == 's' {
				require(!slot || base == 2 && has(o[1]), "a secret in a slot")
				continue
			} else if made = slot; base == 3 {
				public = slices.DeleteFunc(public, func(r string) bool { return r[1:] == o[2][1:] && strings.Contains("xw", o[2][:1]) })
			}
		default:
			require(slices.Contains(strings.Fields("adc add addp address adds and ands cmtst csel csinv dup eor ext mov movi mul not orr sbc sbcs "+
				"shl smulh sub subs tbl umulh ushl ushr usra zip1 zip2"), o[0]), "another instruction")
			made = o[0] == "address" || slices.Contains([]string{"add", "sub", "mov"}, o[0]) && has(o[2:]...)
		}
		if public = slices.DeleteFunc(public, func(r string) bool { return r[1:] == o[1][1:] && o[1][0] != 'v' && o[1][0] != 'q' && o[1][0] != 'd' }); made {
			public = append(public, o[1])
		}
	}
}

// allEntries reads each entry of the tables in the text, and adds it up anew from its teeth.
func allEntries(text string) {
	c, m := comb521(), combRunner(text)
	for s, set := range c.sets {
		size := 1 << (set.teeth - 1)
		for e := range size {
			byteOf := func(b int) *form { return m.read(int64(tablesAt+s<<16+b*size+e), 1).bits(0, 8) }
			xy := [2]*form{zero, zero}
			for n := range 18 {
				i, y := n%9, n/9
				at := int(limbAt(i, y))
				limb := byteOf(15*(at/16)+14).bits(at%16/4, at%16/4+2).shl(56)
				for b := range 7 {
					limb = limb.add(byteOf(15*(at/16) + at%16/8*7 + b).shl(8 * b))
				}
				xy[y] = xy[y].add(limb.shl(58 * i))
			}
			tooth := func(u int) (x, y *big.Int) { return c.curve.ScalarBaseMult(power(set.lowest + set.columns*u).Bytes()) }
			x, y := tooth(set.teeth - 1)
			for u := range set.teeth - 1 {
				a, b := tooth(u)
				if e>>u&1 == 0 {
					b.Sub(c.curve.Params().P, b)
				}
				x, y = c.curve.Add(x, y, a, b)
			}
			require(xy[0].lo.Cmp(x) == 0 && xy[1].lo.Cmp(y) == 0, "another entry")
		}
	}
}

// limbAt is the place of limb i of x or y in a row.
func limbAt(i, y int) int64 {
	if i == 6 {
		return int64(128 + 8*y)
	}
	return int64(64*y + 8*slices.Index(limbInLane[:], i))
}

// lookUps follows the text on a scalar up to the first step, and compares the rows. It returns the runner.
func lookUps(text string, k *big.Int) *runner {
	c, m := comb521(), scalarRunner(text, k)
	m.next("mov", "x3", "#15")
	for j, row := range rowsOf(c, k) {
		for i := range 72 {
			at := fixedValue(m.get("x28")) + int64(c.column(j)+combRow*(i/18)) + limbAt(i%9, i/9%2)
			if x := row[i/18][i/9%2]; x != nil {
				m.read(at, 8).bits(0, 64).within(large(x).bits(58*(i%9), 58*(i%9)+58).extent)
			}
		}
	}
	return m
}

// stepsOfComb follows the first step, two columns and the last step on unknown rows. Each limb that a carry leaves has
// to be tight, and is taken for any tight limb from then on. So the second column finds the state at its widest.
func stepsOfComb(text string) {
	p, c := elliptic.P521().Params().P, comb521()
	defer func() { carried = nil }()
	carried = p
	m, want := lookUps(text, big.NewInt(1)), residues{"one": big.NewInt(1)}
	var rows [16][4][2]*big.Int
	for j := 13; j < 16; j++ {
		for e := range 8 {
			x := zero
			for i := range 9 {
				limb := anyIn(unsigned(bitsOf521(i)))
				m.write(fixedValue(m.get("x28"))+int64(c.column(j)+combRow*(e/2))+limbAt(i, e%2), limb, 8)
				x = x.add(limb.shl(58 * i))
			}
			rows[j][e/2][e%2] = x.sample(p)
		}
	}
	m.loses = true
	for at := 0; at < placeBytes; at += 8 { // a leaf with nothing to add up works on the spare place
		m.write(fixedValue(m.get("x28"))+int64(placeAt(0)+at), anyIn(below(64)), 8)
	}
	follow := carrying(m)
	follow("Lcomb521_column")
	m.set("x3", octets(small(2), 8))
	follow("Lcomb521_end")
	for j := 15; j >= 13; j-- {
		want.take(rows[j])
		want.run([]string{column521, first521}[oneIf(j == 15)])
	}
	want.run(last521)
	for e, name := range []string{"X", "Y", "Z"} {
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

// carrying runs up to a label, as stepsOfComb says.
func carrying(m *runner) func(label string) {
	p := carried
	cut := map[string]bool{} // registers that hold what a carry adds to limbs 0 and 3
	return func(label string) {
		for first := true; first || m.pc != m.label(label); first = false {
			m.pc++
			o := m.lines[m.pc-1]
			for lane := 0; o[0] == "shl" && o[3] == "#3" && lane < 2; lane++ { // a factor counts by its range
				q, _ := m.place(o[2])
				copy(q[8*lane:], octets(anew(joined(q[8*lane:][:8])), 8))
			}
			ends := o[0] == "usra" && o[3] == "#58" || o[0] == "add" && cut[o[3]]
			if m.step(o[0], o[1:]); ends || o[0] == "ushl" && o[3] == "v29.2d" {
				cut[o[1+2*oneIf(ends)]] = !ends
			}
			for lane := 0; ends && lane < 2; lane++ {
				q, _ := m.place(o[1])
				x, tight := joined(q[8*lane:][:8]).bits(0, 64), lost
				for _, r := range []extent{tightLimbs[0], tightLimbs[8]} {
					if x.hi.Cmp(r.hi) <= 0 {
						tight = anyIn(r)
						samples[len(samples)-1] = x.sample(p)
					}
				}
				copy(q[8*lane:], octets(tight, 8))
			}
		}
	}
}

func TestComb521Text(t *testing.T) {
	n := elliptic.P521().Params().N
	for _, k := range []*big.Int{new(big.Int).Div(n, big.NewInt(7)), new(big.Int).Div(n, big.NewInt(11)), new(big.Int).Sub(n, big.NewInt(1))} {
		lookUps(written521(), k)
	}
	stepsOfComb(written521())
	alikeComb521(written521())
	straightComb521(written521())
	allEntries(written521())
}

func TestComb521Refusals(t *testing.T) {
	text, k := written521(), new(big.Int).Div(elliptic.P521().Params().N, big.NewInt(11))
	changed := func(label, from, to string) string { return replaced(text, label, from, to) }
	step := func(name, text string) {
		combStep(&file{print: printA64, names: map[string]string{"row": "x1", "pool": "x27"}}, &[][2]uint64{}, name, text)
	}
	ordered := func(name string, change func(o []int) []int, write func()) func() {
		return func() {
			defer func(was []int) { orders[name] = was }(orders[name])
			orders[name] = change(slices.Clone(orders[name]))
			write()
		}
	}
	column := func(a, b string) func() { return func() { step("column521", strings.Replace(column521, a, b, 1)) } }
	sets := func(s, teeth, columns, lowest int) func() {
		return func() {
			c := comb521()
			c.sets[s] = combSet{teeth, columns, lowest}
			c.argued521()
		}
	}
	reversed := func(o []int) []int { slices.Reverse(o); return o }
	planes := regexp.MustCompile("(Lcomb521_table2:\n(.*\n){4})(.*\n){4}")
	stops(t, map[string]func(){
		"table": func() {
			lookUps(planes.ReplaceAllString(text, "${1}"+strings.Repeat("\t.quad 0x1, 0x1, 0x1, 0x1\n", 4)), big.NewInt(1))
		},
		"entry": func() {
			allEntries(regexp.MustCompile("(Lcomb521_table3:\n(.*\n){99}\t.quad 0x)..").ReplaceAllString(text, "${1}5a"))
		},
		"branch": func() {
			alikeComb521(changed("Lfastp521_core_base_a64_v2_large", "ands xzr", "tbz x8, #1, Lskip\n\thint #0\nLskip:\n\tands xzr"))
		},
		"bit":     func() { straightComb521(changed("Lcomb521_column", "bl L", "tbz x13, #7, Lcomb521_end\n\tbl L")) },
		"word":    func() { straightComb521(changed("Lcomb521_column", "bl L", "cbz x9, Lcomb521_end\n\tbl L")) },
		"flag":    func() { straightComb521(changed("Lcomb521_column", "bl L", "b.ne Lcomb521_end\n\tbl L")) },
		"indexed": func() { straightComb521(changed("Lcomb521_column", "bl L", "ldr x5, [x27, x5]\n\tbl L")) },
		"request": func() { straightComb521(changed("Lcomb521_column", "bl L", "prfm pldl1keep, [x5]\n\tbl L")) },
		"base":    func() { straightComb521(changed("Lleaf521_mm", "mul x", "and x5, x8, #8\n\tmul x")) },
		"loaded":  func() { straightComb521(changed("Lleaf521_mm", "mul x", "ldr x5, [x0, #80]\n\tmul x")) },
		"counter": func() { straightComb521(changed("Lcomb521_column", "cbnz x3", "add x3, x3, x8\n\tcbnz x3")) },
		"alias": func() {
			wholeComb521(changed("Lcomb521_column", "ldr x1", "add x5, x28, #3, lsl #12\n\tstr x1, [x5]\n\tldr x1"), k)
		},
		"pair": func() {
			straightComb521(changed("Lcomb521_column", "ldr x1", fmt.Sprintf("stp x1, x8, [x28, #%d]\n\tldr x1", combKept)))
		},
		"return": func() { straightComb521(changed("Lleaf521_mm", "\tret", "\tret x8")) },
		"link":   func() { straightComb521(changed("Lleaf521_mm", "\tret", "\tmov x30, x8\n\tret")) },
		"halves": func() { straightComb521(changed("Lleaf521_mm", "mul x", "ldp w8, w5, [x0]\n\tmul x")) },
		"line": func() {
			straightComb521(changed("Lleaf521_mm", "\tret", "\tadd x8, x8, x8; tbz x8, #7, Lcomb521_end\n\tret"))
		},
		"cache": func() { straightComb521(changed("Lleaf521_mm", "\tret", "\tdc civac, x8\n\tret")) },
		"count": func() { wholeComb521(changed("Lfastp521_core_base_a64_v2_large", "mov x3, #15", "mov x3, #14"), k) },
		"frame": func() {
			c := comb521()
			c.kept += 16
			c.enter(&file{print: printA64}, "Lfastp521_core_base_a64_v2_large")
		},
		"teeth":    sets(0, 12, 12, 384),
		"index":    func() { lookUps(changed("Lcomb521_look256", "#32", "#31"), k) },
		"sign":     func() { lookUps(changed("Lcomb521_piece128", "eor v14", "orr v14"), k) },
		"top":      func() { lookUps(changed("Lfastp521_core_base_a64_v2_large", "#0x10000", "#0x20000"), k) },
		"odd":      func() { lookUps(changed("Lfastp521_core_base_a64_v2_large", "xzr, ne", "xzr, eq"), k) },
		"signed":   func() { stepsOfComb(changed("Lleaf521_mm", "smulh", "umulh")) },
		"carry":    func() { stepsOfComb(changed("Lleaf521_sm", "adc x", "add x")) },
		"cut":      func() { stepsOfComb(changed("Lleaf521_ms", "v28.16b", "v27.16b")) },
		"multiple": func() { stepsOfComb(changed("Lcomb521_column", "v27.2d, #2", "v27.2d, #1")) },
		"shift":    func() { stepsOfComb(changed("Lcomb521_column", "movi v26.16b, #1", "movi v26.16b, #0")) },
		"wide":     column("N = u*a + qk", "N = 2*u*a + 2*qk"),
		"factor":   column("(H + 2*XV)", "(H + 4*XV)"),
		"between":  column("d1 ~ x2", "between: d1 ~ x2"),
		"left":     column("between: k2 = 2*k", "k2 ~ 2*k"),
		"soon": func() { // H is read in turn 0, and written before it
			step("", "Z = H*XV + FH\n"+strings.Replace(first521, "D ~ one\n\tFH := H*D", "q = H*XV; FH := Z*q", 1))
		},
		"gap":     sets(1, 8, 15, 265),
		"columns": sets(1, 8, 16, 264),
		"turns":   ordered("column521", func(o []int) []int { return o[1:] }, func() { step("column521", column521) }),
		"twice":   ordered("column521", func(o []int) []int { o[0] = o[1]; return o }, func() { step("column521", column521) }),
		"leaf":    ordered("leaf521mm", reversed, func() { leaf(&file{print: printA64}, 'm', 'm') }),
	})
}
