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

// carriesRead follows the carry flag through the text. Random numbers miss a carry that is rare, so this counts instead:
// no carry goes into two sums, and only the top of these many sums is read by nothing.
func carriesRead(text string) {
	const unread = 28
	lost, sums, others := 0, 1, 0
	for _, o := range newRunner(text).lines {
		is := func(names ...string) bool { return slices.Contains(names, o[0]) }
		if is("adc", "adcs", "sbc", "sbcs") {
			sums++
			require(sums == 1, "a carry is read twice, or not set")
		} else if strings.HasPrefix(o[0], "cs") || strings.HasPrefix(o[0], "b.") || is("ccmp") {
			others++
		}
		if sets := is("adds", "adcs", "subs", "sbcs"); sets || is("cmp", "cmn", "ccmp", "tst", "ands", "b", "br", "ret") {
			lost += oneIf(sums+others == 0)
			sums, others = oneIf(is("b", "br", "ret")), oneIf(!sets)
		}
	}
	require(lost == unread, "another number of carries is not read")
}

// routineOut follows the way out of the routines on P-521, for any limbs below 2^62.
func routineOut(text string) {
	m, in, out, p := newRunner(text), zero, zero, below(521).hi
	m.writes = func(at int64) bool { return 0 <= at && at < 72 }
	m.set("x0", octets(zero, 8))
	m.set("x26", octets(small(128), 8))
	for i := range 9 {
		limb := anyIn(below(62))
		m.write(int64(128+8*i), limb, 8)
		in = in.add(limb.shl(58 * i))
	}
	m.pc = m.label("Lroutine_out521")
	m.run("Lroutine_out_next")
	for i := range 9 {
		out = out.add(m.read(int64(8*i), 8).bits(0, 64).shl(64 * i))
	}
	out.within(below(522).plus(between(0, -2)))
	congruent(p, out, in)
}

// leavesNoWord runs up to the first look-up on two scalars that differ in every word. Only these registers may differ.
func leavesNoWord(bits int, run func(k *big.Int) *runner, but ...string) {
	k := func(d int64) *big.Int { k := new(big.Int).Div(below(bits).hi, big.NewInt(d)); return k.SetBit(k, 0, 1) }
	a, b := run(k(11)), run(k(13))
	for _, r := range xs(0, 30) {
		kept := a.get(r).known() && a.get(r).lo.Cmp(b.get(r).lo) != 0
		require(!kept || slices.Contains(but, r), r+" keeps a word of the scalar")
	}
}

func scalarForgotten(text string) {
	in := func(m *runner, at int64, k *big.Int, from string) *runner {
		for _, r := range xs(2, 28) {
			m.set(r, octets(zero, 8))
		}
		m.set("x0", octets(zero, 8))
		m.set("x1", octets(small(at), 8))
		m.set("sp", octets(small(1<<16), 8))
		m.write(1<<16+scalarAt384, small(at), 8)
		m.put(at, tight, large(k))
		m.writes, m.pc = func(int64) bool { return true }, m.label(from)
		return m
	}
	leavesNoWord(521, func(k *big.Int) *runner { // x17 is loaded next, x11 and x12 by the routine
		at := memoryAt + int64(work)
		m := start(text, "neon521", 0, 0, order{"CHECK", 0, memoryAt, at, at + 72}, order{"BASE", 0, memoryAt, at, memoryAt})
		for _, r := range xs(6, 24) {
			m.set(r, octets(zero, 8))
		}
		m.write(at, large(k), 72)
		m.write(at+72, large(elliptic.P521().Params().N), 72)
		m.write(memoryAt+int64(8*layout("CHOICE")), zero, 8)
		m.run("Lroutine_loaded")
		return m
	}, "x11", "x12", "x17")
	leavesNoWord(521, func(k *big.Int) *runner { m := scalarRunner(written521From(text), k); m.next("ldur"); return m }, "x7")
	leavesNoWord(384, func(k *big.Int) *runner {
		m := in(combRunner384(text[strings.Index(text, "\nLfastp384_core_base"):]), 144, k, "Lfastp384_core_base_a64h_v2_large")
		m.next("ldur")
		return m
	}, "x7")
	leavesNoWord(384, func(k *big.Int) *runner { // the last digits are in x1 to x3
		m := in(newRunner(text), 144, k, "Ltimes384_digits")
		m.run("Ltimes384_rows")
		return m
	}, "x1", "x2", "x3", "x7")
}

// framesTold follows sp through the routines: each move keeps it aligned and is followed by the size of the frame for
// unwinders, which find the caller's registers where they were stored.
func framesTold(text string) {
	lines, depth := strings.Split(text[strings.Index(text, "\nLfastp521_core_base"):], "\n"), 0
	stored := map[string]int{} // by the number of the register for unwinders
	for i, line := range lines {
		if w := regexp.MustCompile(`^\t(add|sub) sp, sp, #(\d+)(, lsl #12)?$`).FindStringSubmatch(line); w != nil {
			depth += integer(w[2]) << (12 * oneIf(w[3] != "")) * (1 - 2*oneIf(w[1] == "add"))
			require(depth%16 == 0 && lines[i+1] == fmt.Sprint("\t.cfi_def_cfa 31, ", depth), "another frame")
		} else if w := regexp.MustCompile(`^\tstp ([xd])(\d+), [xd]\d+, \[sp, #(\d+)\]$`).FindStringSubmatch(line); w != nil && depth == 160 {
			for k := range 2 {
				stored[fmt.Sprint(integer(w[2])+k+64*oneIf(w[1] == "d"))] = integer(w[3]) + 8*k - depth
			}
		} else if w := strings.Fields(strings.ReplaceAll(line, ",", "")); len(w) == 3 && w[0] == ".cfi_offset" {
			require(stored[w[1]] == integer(w[2]), "a register lies elsewhere")
			delete(stored, w[1])
		} else if line == "\t.cfi_endproc" {
			require(len(stored) == 0, "a register is not told")
		} else if r, ok := strings.CutPrefix(line, "\t.cfi_register 30, "); ok {
			require(lines[i-1] == "\tmov x"+r+", x30", "the return address lies elsewhere")
		}
	}
}

// framesKeep runs the head and the tail of each routine. Registers of the caller lie where unwinders are told, and come back.
func framesKeep(text string) {
	kept := append(xs(19, 12), keptVectors...)
	for _, part := range strings.Split(text, "\n\thint #25\n")[2:] { // the machine comes first
		head, rest, _ := strings.Cut(part, "\t.cfi_offset")
		_, tail, _ := strings.Cut(rest, "\t.cfi_def_cfa 31, 160\n")
		tail, _, _ = strings.Cut(tail, "\tret\n")
		m, was := newRunner(head+"\nLbody:\n"+tail+"Lend:\n"), map[string]*form{}
		m.writes = func(at int64) bool { return -160 <= at && at < 0 }
		m.set("sp", octets(zero, 8))
		for _, r := range kept {
			was[r] = anyIn(below(64))
			m.set(r, octets(was[r], 8))
		}
		m.run("Lbody")
		for i, r := range kept {
			m.read(int64(8*i-160), 8).sub(was[r]).within(between(0, 0))
			m.set(r, octets(zero, 8))
		}
		m.run("Lend")
		for _, r := range kept {
			m.get(r).sub(was[r]).within(between(0, 0))
		}
		m.get("sp").within(between(0, 0))
	}
}

// probed follows sp ahead of each routine: no page of its stack is stepped over. Only the top of the machine's frame
// counts as touched before.
func probed(text string) {
	m := newRunner(text)
	for pc, depth, touched := m.label("Lroutine_loaded"), 0, -frameSize; pc < m.label("Lroutine_ahead"); pc++ {
		switch o := strings.Join(m.lines[pc], " "); {
		case strings.HasPrefix(o, "add sp"):
			panic("sp moves up")
		case o == "str xzr sp ]":
			require(depth-touched <= 4096, "a page is not touched")
			touched = depth
		case strings.HasPrefix(o, "sub sp sp #"):
			depth += integer(m.lines[pc][3])
		case strings.HasPrefix(o, "bl Lfastp"):
			require(touched == depth && depth >= stackOf(m.lines[pc][1]), "the stack is not reached")
			depth, touched = 0, 0
		}
	}
}

// endClears follows END: it clears the memory below the elements, its frame down from the saved registers, and below that
// four pages, or as many as byte n − 2 of CHOICE says. It writes nothing else.
func endClears(text string) {
	for n, pages := range map[int]int64{1: 4, 2: 9, 3: 4} {
		m := start(text, "neon384", 0, 0)
		m.write(programAt, small(int64(code("END")|n<<8)), 8)
		m.write(memoryAt+int64(8*layout("CHOICE")), small(0x2a00_0000_0501_0009), 8)
		m.run("LEND")
		top, end := fixedValue(m.get("x29"))-144, fixedValue(m.get("sp"))-4096*pages
		m.writes = func(at int64) bool {
			return end <= at && at < top || memoryAt <= at && at < memoryAt+int64(fieldAt)
		}
		m.run("Lreturn")
		for _, part := range [][2]int64{{end, top}, {memoryAt, memoryAt + int64(fieldAt)}} {
			for at := part[0]; at < part[1]; at += 8 {
				m.read(at, 8).within(between(0, 0))
			}
		}
	}
}

func TestRoutinesA64(t *testing.T) {
	text := written()
	carriesRead(text)
	routineOut(text)
	scalarForgotten(text)
	framesTold(text)
	framesKeep(text)
	probed(text)
	endClears(text)
	stops(t, map[string]func(){
		"call":        func() { scalarForgotten(replaced(text, "Lroutine_call", "mov x24, xzr", "")) },
		"comb":        func() { scalarForgotten(replaced(text, "Lfastp384_core_base_a64h_v2_large", "mov x23, xzr", "")) },
		"frame":       func() { framesTold(replaced(text, "Ltimes384_end", ".cfi_def_cfa", ".cfi_same_value")) },
		"return":      func() { framesTold(replaced(text, "Ltimes384s_run", "30, 29", "30, 28")) },
		"saved":       func() { framesKeep(replaced(text, "Lfastp521_core_mul_a64_v2", "stp x21, x22", "stp x21, x23")) },
		"restored":    func() { framesKeep(replaced(text, "Ltimes384s_join", "ldp d12, d13, [sp, #128]", "")) },
		"probe":       func() { probed(replaced(text, "Lroutine_not3", "str xzr, [sp]", "")) },
		"first probe": func() { probed(replaced(text, "Lroutine_loaded", "str xzr, [sp]", "")) },
		"up":          func() { probed(replaced(text, "Lroutine_not3", "sub sp, sp", "add sp, sp")) },
		"depth":       func() { endClears(replaced(text, "Lclear_memory", "#15", "#14")) },
		"pages":       func() { endClears(replaced(text, "LEND", "ands x3, x3", "ands x3, x2")) },
		"inner carry": func() { carriesRead(replaced(text, "Lcomb384_column", "adcs", "adds")) },
		"last carry":  func() { carriesRead(replaced(text, "Ltimes384_add", "sbc ", "sub ")) },
		"first carry": func() { carriesRead(replaced(text, "Ltimes384_add", "adds", "add")) },
		"below":       func() { routineOut(replaced(text, "Lroutine_out521", "\n", "\n\tstur xzr, [x0, #-8]\n")) },
		"limb":        func() { routineOut(replaced(text, "Lroutine_out521", "x20, lsr #58", "x20, lsr #59")) },
		"mask":        func() { routineOut(replaced(text, "Lroutine_out521", "0x1ffffffffffffff", "0x3ffffffffffffff")) },
		"word":        func() { routineOut(replaced(text, "Lroutine_out521", "adcs x12, x12, xzr", "mov x12, x12")) },
	})
}
