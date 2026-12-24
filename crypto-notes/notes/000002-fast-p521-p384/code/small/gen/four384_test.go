package main

import (
	"math/big"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// textFrom is the text from a label to the first line that begins so.
func textFrom(text, label, end string) string {
	_, text, _ = strings.Cut(text, "\n"+label+":\n")
	text, _, _ = strings.Cut(text, "\n"+end)
	return text + "\n"
}

// fourInWords ties the two products in general registers to the routines that words384Routines follows: numbers miss
// their rare carries.
func fourInWords(text string) {
	sums := func(text string) (o []string) {
		for _, line := range strings.Split(text, "\n") {
			if regexp.MustCompile("^\t[a-z]+ x").MatchString(line) && !regexp.MustCompile("^\t(ld|st)|x28|lanes").MatchString(line) {
				o = append(o, line)
			}
		}
		return o
	}
	product, square := sums(textFrom(text, "Lsingle384w", "\tret")), sums(textFrom(text, "Lsquare384w", "\tb ")+textFrom(text, "Lreduce384w", "\tret"))
	require(slices.Equal(sums(textFrom(text, "Lproducts384w", "\tret")), slices.Repeat(product, 2)), "other products")
	require(slices.Equal(sums(textFrom(text, "Lsquares384w", "Lproduct384w_done")), slices.Repeat(square, 2)), "other squares")
}

// fourInLanes follows the two products in lanes on any six words, up to W + t·2^384 and then through the sums of wordsOf.
func fourInLanes(text, label, end string) {
	var lines []string
	for _, line := range strings.Split(textFrom(text, label, end), "\n") {
		if strings.Contains(line, "/* lanes") || regexp.MustCompile("^\t[a-z0-9]+ v").MatchString(line) {
			lines = append(lines, line)
		}
	}
	p := shapes[0].prime()
	for n := range int64(6) {
		t, mask := n/2-1, -(n % 2)
		m, in := newRunner(strings.Join(lines, "\n")), map[string]*form{}
		m.writes = func(int64) bool { return true }
		for k, r := range []string{"x0", "x3", "x1", "x30"} {
			m.set(r, octets(small(int64(48*k)), 8))
			in[r] = zero
			for j := range 8 {
				limb := anyIn(below(48))
				m.write(int64(48*k+6*j), limb, 6)
				in[r] = in[r].add(limb.shl(48 * j))
			}
		}
		m.set("x28", octets(small(1<<12+4), 8))
		m.set("sp", octets(small(1<<14), 8))
		held := func() *form {
			x := zero
			for i, r := range xs(13, 6) {
				word, _ := m.place(r)
				x = x.add(joined(slices.Concat(word, cleared[:1])).shl(64 * i))
			}
			return x
		}
		steps := func(n int) {
			for range n {
				m.pc++
				m.step(m.lines[m.pc-1][0], m.lines[m.pc-1][1:])
			}
		}
		for slices.ContainsFunc(m.lines[m.pc+1:], func(o []string) bool { return o[0] == "sshr" }) {
			steps(1)
		}
		carry := m.lines[m.pc] // t, from limb 7
		top, _ := m.place(carry[2])
		top = slices.Clone(top)
		steps(1)
		m.set(carry[1], slices.Repeat(octets(small(t), 8), 2))
		for lane, factors := range [][2]string{{"x0", "x1"}, {"x3", "x30"}} {
			m.write(int64(1<<14+framePlaces+24*lane), small(1<<10), 8)
			m.next("adds")
			limb := joined(top[8*lane:][:8]).signed(64)
			limb.within(between(-1<<45, 1<<48+1<<45-1))
			whole := held().add(limb.bits(48, noEnd).shl(384))
			whole.sub(limb.shl(336)).within(below(336))
			congruent(p, whole, in[factors[0]].mul(in[factors[oneIf(label[1] == 'p')]]))
			words, w := anyWords(6)
			for i, r := range xs(13, 6) {
				m.set(r, octets(words[i], 8))
			}
			m.next("sbc")
			held().add(m.carry.shl(384)).sub(w).within(extent{over384, over384}.times(between(t+1, t+1)))
			m.next("lsr")
			m.get("x20").sub(m.carry).within(between(-1, -1))
			m.set("x20", octets(small(mask), 8))
			w = held()
			m.next("ldr")
			held().add(m.carry.shl(384)).sub(w).within(extent{p, p}.times(between(-mask, -mask)))
			steps(4)
			joined(append(slices.Collect(func(yield func(octet) bool) {
				for i := range int64(48) {
					yield(m.memory[1<<10+i])
				}
			}), cleared[0])).sub(held()).within(between(0, 0))
		}
	}
}

// twiceInWords follows TWICE of words384 in its parts: the cut of any words, turns on unknown limbs, and the join up to
// Lbelow384w, which takes numbers below 2p. Then it runs three turns on numbers. The limbs lie where shapes[0] has its
// elements 6 to 9.
func twiceInWords(text string) {
	s := shapes[0]
	p, at := s.prime(), func(k, i int) int64 { return s.address(0) + int64(48*(4+k)+8*i) }
	s.fresh(func(s shape) {
		m := start(text, "words384", 0, 14*48, order{"TWICE", 1, s.address(0), memoryAt, memoryAt})
		var in [4]*form
		for k := range in {
			in[k] = anyIn(below(384))
			for i := range 6 {
				m.write(at(k, i), in[k].bits(64*i, 64*i+64), 8)
			}
		}
		m.run("LTWICE384p")
		var before []*form
		for k := range in {
			s.element(m, 6+k).sub(in[k]).within(between(0, 0))
			before = append(before, large(s.fill(m, 6+k).sample(p)))
			m.write(at(k, 0), zero, 48)
		}
		m.forgets = p
		m.loop("Ltwice384p")
		m.run("Ltwice384w_join")
		for k, x := range doubled(p, before) {
			congruent(p, large(s.element(m, 6+k).sample(p)), x)
		}
		carried = nil
		limbs, joined := s.fill(m, 6), zero
		m.run("Lbelow384w")
		for i, r := range append(words384.x[:6:6], words384.u[0]) {
			joined = joined.add(m.get(r).bits(0, 64).shl(64 * i))
		}
		joined.within(extent{new(big.Int), new(big.Int).Lsh(p, 1)}.plus(between(0, -1)))
		congruent(p, joined, limbs)
	})
	m := start(text, "words384", 0, 14*48/3, order{"TWICE", 3, s.address(0), memoryAt, memoryAt})
	var before []*form
	for k := range 4 {
		before = append(before, large(new(big.Int).Rand(random, p)))
		m.write(at(k, 0), before[k], 48)
	}
	m.run("LEND")
	for k, x := range doubled(p, doubled(p, doubled(p, before))) {
		require(m.read(at(k, 0), 48).lo.Cmp(x.sample(p)) == 0, "another result")
	}
}

// open follows PLUS, MINUS and LESS, which carry nothing.
func open(text string) {
	for _, s := range shapes {
		for _, name := range []string{"PLUS", "MINUS", "LESS"}[:2+oneIf(s.limbs == 8)] {
			m := start(text, s.entry, 0, s.limbs*s.size, order{name, 2, s.address(0), s.address(2), s.address(4)})
			a, b := [2]*form{s.fill(m, 2), s.fill(m, 3)}, [2]*form{s.fill(m, 4), s.fill(m, 5)}
			m.run("LEND")
			sums := s
			sums.result = s.wider(1).limb
			for k := range 2 {
				sums.element(m, k).sub(a[k].add(b[k].mul(small(int64(2*oneIf(name == "PLUS") - 1))))).within(between(0, 0))
			}
		}
	}
}

// taken lists the units that products go through, which results do not tell: g for a group, 1, 2 or 3 for so many
// products, s where they are squares, w for three with one in words. Under FASTP_PAIRS the forms on limbs stay out,
// whose short columns may look like addresses.
func taken(text string) {
	const program = "MUL1 SQR1 MULBY1 SQR1 ADD1 SQR1 SQR1 SQR1 SQR1 SQR9 ADD1 SQR3 ADD1 SQR2 ADD1 SQR1 ADD1 " +
		"MUL1 MUL1 MUL1 MUL1 MULBY9 ADD1 MUL3 ADD1 MUL2 ADD1 MUL1 ADD1 SQR2 MUL7 SQR1 MUL1 SQR6 ADD1 " +
		"SQR1 SQR9 ADD1 SQR2 SQR9 ADD1 SQR1 SQR1 SQR1"
	const three = "ggs gsgsgsgsgs gs gs gs ggggg g g g gggggsgs gsgsgsgs gsgsgsgs gs"
	cpu, _ := enums(source("c/fastp.h"))
	words := shape{"words384", 6, 8, 64, shapes[0].at, alike(below(63)), nil, false, false}
	for _, c := range []struct {
		shape
		mode int
		want string
	}{
		{shapes[0], 0, three},
		{shapes[1], 0, "11s11s 1s1s1s1s3s3s3s 3s 1s1s 1s 1111333 3 11 1 1s1s3311s13s3s 1s3s3s3s 1s1s3s3s3s 1s1s1s"},
		{shapes[1], cpu["FASTP_PAIRS"], "2s2s 2s2s2s2s2s2s1s 2s1s 2s 1s 223w3w3w 3w 2 1 2s3w3w2s2s2s2s1s 2s2s2s2s2s 2s2s2s2s2s1s 2s1s"},
		{shapes[2], 0, three},
		{shapes[3], 0, three},
		{words, 0, "g gsgsgss sss ss s ggg1 111 11 1 ggggss gsgsss gsgssss sss"},
	} {
		var orders []order
		for i, o := range strings.Fields(program) {
			orders = append(orders, order{o[:len(o)-1], int(o[len(o)-1] - '0'), c.address(20 + 10*i), c.address(0), c.address(10)})
		}
		m, marks, got := start(text, c.entry, c.mode, c.limbs*c.size, orders...), map[int]string{}, ""
		for k := range 20 {
			c.numbers().fill(m, k)
		}
		for name, at := range m.labels {
			for pattern, mark := range map[string]string{"placed": "g", "single": "1", "pair": "2", "three": "3", "squares?": "s", "ADD": " "} {
				if w := regexp.MustCompile("^L" + pattern + "\\d+[sw]?(_square|_pairs)?$").FindStringSubmatch(name); w != nil {
					marks[at] = map[string]string{"": mark, "_square": "s", "_pairs": "w"}[w[1]]
				}
			}
		}
		for ; m.pc != m.label("LEND"); m.step(m.lines[m.pc-1][0], m.lines[m.pc-1][1:]) {
			got += marks[m.pc]
			m.pc++
		}
		require(got == c.want, c.entry+" takes "+got)
		for n := range 3 { // the count of the next instruction has eight bits
			m = start(text, c.entry, c.mode, 0, order{"MUL", n + 1, c.address(9), c.address(0), c.address(3)}, order{"MUL", 255, c.address(20), c.address(0), c.address(3)})
			for ; marks[m.pc] == ""; m.step(m.lines[m.pc-1][0], m.lines[m.pc-1][1:]) {
				m.pc++
			}
			m.get(map[bool]string{true: "x9", false: "x3"}[marks[m.pc] == "2"]).within(between(1, 255))
		}
	}
}

func TestFour384(t *testing.T) {
	text := written()
	products := func(text string) { fourInLanes(text, "Lproducts384w", "\tret") }
	squares := func(text string) { fourInLanes(text, "Lsquares384w", "Lproduct384w_done") }
	fourInWords(text)
	products(text)
	squares(text)
	twiceInWords(text)
	open(text)
	taken(text)
	stops(t, map[string]func(){
		"word":   func() { fourInWords(replaced(text, "Lsquares384w", "adcs x9, x9, x16", "")) },
		"column": func() { products(replaced(text, "Lproducts384w", "smlal2", "smlsl2")) },
		"p":      func() { squares(replaced(text, "Lsquares384w", "adcs x19, x19, x20", "")) },
		"cut":    func() { twiceInWords(replaced(text, "Ltwice384w_cut", "#32", "#33")) },
		"turn":   func() { twiceInWords(replaced(text, "Ltwice384p", "ssra", "usra")) },
		"join":   func() { twiceInWords(replaced(text, "Ltwice384w_join", "mov x25, x11", "mov x25, x12")) },
		"less":   func() { open(replaced(text, "Lminus384s", "sub v3", "add v3")) },
		"count":  func() { taken(replaced(text, "Lfew521s", "ubfx x9", "sbfx x9")) },
		"limbs":  func() { taken(replaced(text, "Lthree521", "cbnz", "cbz")) },
	})
}
