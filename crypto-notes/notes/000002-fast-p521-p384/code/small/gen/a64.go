package main

import (
	"fmt"
	"math/bits"
	"path"
	"regexp"
	"runtime"
	"slices"
	"strings"
)

func init() {
	files["aarch64"] = func(f *file) {
		a64(f)
		text := f.String()
		f.written.Reset()
		f.written.WriteString(toAsk.ReplaceAllStringFunc(text, func(x string) string {
			m := toAsk.FindStringSubmatch(x)
			return fmt.Sprint(codeBytes(text, m[1], m[2])/256 - 3)
		}))
	}
}

// toAsk stands for the code of a field, in pieces of 256 bytes, less the three by which requests reach ahead. They stay
// within it: on Apple's M4, requests for code that the process has never run cost microseconds a call.
var toAsk = regexp.MustCompile(`pieces\((\w+),(\w+)\)`)

// codeBytes counts the bytes of instructions from one label to another.
func codeBytes(text, first, last string) (n int) {
	_, text, found := strings.Cut(text, "\n"+first+":")
	text, _, ends := strings.Cut(text, "\n"+last+":")
	require(found && ends, "no code from "+first+" to "+last)
	for _, line := range strings.Split(text, "\n") {
		n += 4 * oneIf(len(line) > 1 && line[0] == '\t' && 'a' <= line[1] && line[1] <= 'z')
	}
	return n
}

// The machine of c/machine.h on AArch64. All of it is assembly, the rare instructions too, since a compiler may turn
// masks and carries into branches (chapter 13) and leaves spilled secrets where nothing clears them.
//
// enterA64 prints the conventions and the map of the frame at the head of the text. x18 is left alone. Addresses and
// counts have places of their own. LOAD, STORE, DIGITS, SCAN and INVERT load short pieces of numbers through vector registers.
const frameColumns, framePair, frameConstants = 16, 160, 208
const (
	frameDIT = 368 + 8*iota
	frameField
	frameOK
	frameTables
	frameIn
	_
	frameOut
	frameLoop
	frameTurns
	framePairs
	frameAhead
	frameSize = frameAhead + 32 + 144 // with the registers saved
)

// The numbers of the fields. Bit 1 says that a field has no constants in the frame, and bit 2 that it is words384.
const neon384Is, neon521Is, sve384Is, sve521Is, words384Is = 0, 1, 2, 3, 6

// inRow is the first of places that are stored together, and so have to follow each other.
func inRow(at ...int) int {
	for i := range at {
		if at[i] != at[0]+8*i {
			panic("not in a row")
		}
	}
	return at[0]
}

// fixed has the names that all units know: registers, and byte offsets in the frame or the memory.
var fixed = map[string]any{"d": "x0", "a": "x1", "b": "x2", "n": "x3", "op": "x4", "code": "w5", "pc": "x27", "mem": "x28",
	"frameDIT": frameDIT, "frameField": frameField, "frameOK": frameOK, "frameTables": frameTables, "frameIn": frameIn,
	"frameOut": frameOut, "frameLoop": frameLoop, "frameTurns": frameTurns, "framePairs": framePairs, "frameAhead": frameAhead, "frameSize": frameSize,
	"digitsAt": digitsAt, "work": work, "mode": 8 * layout("MODE"), "dit": "s3_3_c4_c2_5"}

// shortLoad matches forms that the units leave to vector registers: loads of one or two bytes to a general register, and
// of four bytes or a pair of them at an address that the instruction moves or takes from an index.
var shortLoad = regexp.MustCompile(`(?m)^\s*(ldu?rs?[bh] |(ld[rp] w|ld[rp]sw x)[^\[]*\[\w+(\],|, [xw]|[^\]]*\]!))`)

var aName = regexp.MustCompile(`\{(w:)?[a-z][a-zA-Z0-9]*\}`)

// printA64 replaces the names in braces, those of the unit first. {w:x} is the low half of the register x.
func printA64(f *file, op string) string {
	text := aName.ReplaceAllStringFunc(op, func(s string) string {
		name, half := strings.CutPrefix(s[1:len(s)-1], "w:")
		value := f.names[name]
		if value == "" && fixed[name] == nil {
			panic("unknown name " + s)
		} else if value == "" {
			value = fmt.Sprint(fixed[name])
		}
		if half {
			return "w" + value[1:]
		}
		return value
	})
	if shortLoad.MatchString(text) {
		panic("a short load: " + text)
	}
	return text
}

// unit opens a part of the text: it takes the names given as "name=value name=value", and prints doc and the names of
// registers.
func unit(f *file, names string, doc ...string) {
	_, source, _, _ := runtime.Caller(1)
	doc = append(doc, registers(names)...)
	f.line("\n/* %s (gen/%s) */", strings.ReplaceAll(strings.Join(doc, "\n * "), " \n", "\n"), path.Base(source))
	f.names = map[string]string{}
	for _, pair := range strings.Fields(names) {
		name, value, _ := strings.Cut(pair, "=")
		f.let(name, value)
	}
}

// registers lists the pairs whose value is a register, in lines.
func registers(names string) (lines []string) {
	line := "Names:"
	for _, pair := range regexp.MustCompile(`\w+=[xwv]\d+`).FindAllString(names, -1) {
		if len(line)+len(pair) > 110 {
			lines, line = append(lines, line), " "
		}
		line += " " + pair
	}
	if line == "Names:" {
		return nil
	}
	return append(lines, line)
}

// asm writes a text of instructions and labels, one a line. What follows // is printed above its line.
func asm(f *file, text string) {
	for _, line := range strings.Split(text, "\n") {
		line, comment, _ := strings.Cut(line, "//")
		if comment != "" {
			f.note("%s", strings.TrimSpace(comment))
		}
		if line = strings.TrimSpace(line); strings.HasSuffix(line, ":") {
			f.line("%s", printA64(f, line))
		} else if line != "" {
			f.op("%s", line)
		}
	}
}

// xs names n registers from x[from] on, without x18.
func xs(from, n int) (r []string) {
	for i := from; len(r) < n; i++ {
		if i != 18 {
			r = append(r, fmt.Sprint("x", i))
		}
	}
	return r
}

func zeros(n int) []string { return slices.Repeat([]string{"xzr"}, n) }

// words loads (ld) or stores (st) the registers r at byte offset at of base.
func words(f *file, how string, r []string, base string, at int) {
	for i := 0; i < len(r); i += 2 {
		if i+1 < len(r) {
			f.op("%sp %s, %s, [%s, #%d]", how, r[i], r[i+1], base, at+8*i)
		} else {
			f.op("%sr %s, [%s, #%d]", how, r[i], base, at+8*i)
		}
	}
}

// chain sets to = a op b with carries, for op add or sub.
func chain(f *file, op string, to, a, b []string) {
	for i := range to {
		f.op("%ss %s, %s, %s", op, to[i], a[i], b[i])
		if op == "add" {
			op = "adc"
		} else if op == "sub" {
			op = "sbc"
		}
	}
}

// tree branches to the label of the code, for the codes from lo to hi. Codes below lo go where lo goes, and codes
// above hi where hi or hi − 1 goes.
func tree(f *file, lo, hi int, label func(code int) string) {
	if lo == hi {
		f.op("b %s", label(lo))
		return
	}
	mid := (lo + hi + 1) / 2
	above := label(hi)
	if mid+1 < hi {
		above = fmt.Sprintf("%s_above", label(mid))
	}
	f.op("cmp {code}, #%d", mid)
	f.op("b.eq %s", label(mid))
	if mid < hi {
		f.op("b.hi %s", above)
	}
	tree(f, lo, mid-1, label)
	if mid+1 < hi {
		f.line("%s:", above)
		tree(f, mid+1, hi, label)
	}
}

func a64(f *file) {
	f.print = printA64
	enterA64(f)
	dispatchA64(f)
	numbersA64(f)
	invertA64(f)
	digitsA64(f)
	callRoutinesA64(f)
	field384NEON(f)
	field384Words(f)
	twice384Words(f)
	ifSVE(f, func() {
		f.line("\t.arch_extension sve2")
		field384SVE(f)
		field521SVE(f)
		f.line("\t.arch_extension nosve")
	})
	field521A64(f)
	neon384.limbs48(f)
	threes521(f)
	step521(f)
	leaveA64(f)
	f.line("\t.cfi_endproc\nendfunction fastp_run_neon521")
	base521A64(f)
	times521A64(f)
	base384A64(f)
	times384A64(f)
	ifSVE(f, func() {
		f.line("\t.arch_extension sve\n\t.arch_extension sve2")
		times384SVE(f)
		f.line("\t.arch_extension nosve")
	})
}

// ifSVE writes what FASTP_NO_SVE leaves out.
func ifSVE(f *file, body func()) {
	f.line("#ifndef FASTP_NO_SVE")
	body()
	f.line("#endif")
}

var keptVectors = []string{"d8", "d9", "d10", "d11", "d12", "d13", "d14", "d15"}

// saved stores or loads the registers that a call has to keep.
func saved(f *file, how string) {
	words(f, how, xs(19, 10), "x29", -144)
	words(f, how, keptVectors, "x29", -64)
}

func enterA64(f *file) {
	at := func(bytes int, what string) string { return fmt.Sprintf("%5d %s", bytes, what) }
	unit(f, "field=x9 bits=x10 was=x11",
		"The machine of c/machine.h. x27 (pc) points to the next instruction and x28 (mem) to the memory all through a run.",
		"A unit starts with the addresses d, a, b in x0 to x2, the count n in x3 and the instruction in x4. It may change all",
		"registers but these two, x29, sp and the platform's, and ends in a branch to the next instruction. But for NEXT, it",
		"moves x27 only past words that it takes from the program. x30 is saved on entry, so units call their routines with",
		"bl. All units lie within the last entry, in one range for unwinding. No branch but ret is indirect, so only the",
		"entries have landing pads.",
		"",
		"The frame, in bytes from sp:",
		at(0, "two addresses (neon521)"),
		at(frameColumns, "columns of products"),
		at(framePair, "addresses and counts (neon521, sve)"),
		at(frameConstants, "constants (neon521) or addresses and counts (sve)"),
		at(frameDIT, "DIT as it was"),
		at(frameField, fmt.Sprintf("the field: %d neon384, %d neon521, %d sve384, %d sve521, %d words384; bit 1 if it has no constants here",
			neon384Is, neon521Is, sve384Is, sve521Is, words384Is)),
		at(frameOK, "ok: all ones until a check fails, then zero"),
		at(frameTables, "the addresses of tables, two inputs and output"),
		at(frameLoop, "the start of the loop, and the turns to come"),
		at(framePairs, "the bit FASTP_PAIRS"),
		at(frameAhead, "the code that SCAN and INVERT ask for next, of the field and of the shared units, and the pieces left of the first"),
		at(frameSize-144, "the caller's registers"),
		"",
		"The entries set PSTATE.DIT if MODE has FASTP_DIT, with a barrier behind the write on every path (chapter 13).",
		"Newer instructions are spelled so that older assemblers take them: hint #34 is bti c, #25 paciasp, and",
		"s3_3_c4_c2_5 is DIT.")
	entry := func(name string, number int, first, last string) { // and the code that SCAN and INVERT ask for
		f.let("name", name, "number", number, "first", first, "last", last)
		asm(f, `
			function fastp_run_{name}
			.cfi_startproc
			hint #34
			mov {field}, #{number}
			adr x12, {first}
			mov x14, #pieces({first},{last})
			b Lenter
			.cfi_endproc
			endfunction fastp_run_{name}`)
	}
	entry("neon384", neon384Is, "LMUL384", "LGET384")
	entry("words384", words384Is, "Lsingle384w", "LGET384w")
	ifSVE(f, func() {
		entry("sve384", sve384Is, "LMUL384s", "LGET384s")
		entry("sve521", sve521Is, "LMUL521s", "LGET521s")
	})
	f.let("number", neon521Is)
	asm(f, `
		function fastp_run_neon521
		.cfi_startproc
		hint #34
		mov {field}, #{number}
		adr x12, Lthree521
		mov x14, #pieces(Lthree521,LEND)
	Lenter:
		hint #25
		.cfi_negate_ra_state
		stp x29, x30, [sp, #-16]!
		.cfi_def_cfa_offset 16
		.cfi_offset x29, -16
		.cfi_offset x30, -8
		mov x29, sp
		.cfi_def_cfa_register x29
		sub sp, sp, #{frameSize}`)
	saved(f, "st")
	for i, r := range append(xs(19, 10), keptVectors...) {
		f.op(".cfi_offset %s, %d", r, 8*i-160)
	}
	f.ops("mov {pc}, x0", "mov {mem}, x1")
	f.ops("adr x13, Lnext384", "stp x12, x13, [sp, #{frameAhead}]", fmt.Sprintf("str x14, [sp, #%d]", frameAhead+16))
	f.ops("cmp {field}, #1", "b.ne Lenter_constants") // only neon521 has some
	storeConstants(f)
	f.line("Lenter_constants:")
	f.note("ok, then tables, inputs, output, loop and turns; −1 also stands for a DIT that is left alone")
	bit := func(name string) int { return bits.TrailingZeros(uint(layout(name))) }
	f.let("pairs", layout("FASTP_PAIRS"), "hasDIT", bit("FASTP_DIT"), "hasSB", bit("FASTP_SB"), "ditAndField", inRow(frameDIT, frameField))
	f.op("mov {was}, #-1")
	words(f, "st", []string{"{was}", "x2", "x3", "x4", "x5", "xzr", "xzr"}, "sp",
		inRow(frameOK, frameTables, frameIn, frameIn+8, frameOut, frameLoop, frameTurns))
	asm(f, `
		ldr {bits}, [{mem}, #{mode}]    // MODE, from which FASTP_PAIRS, FASTP_DIT and FASTP_SB are read in turn
		and x12, {bits}, #{pairs}
		str x12, [sp, #{framePairs}]
		tbz {bits}, #{hasDIT}, Lenter_barrier
		mrs {was}, {dit}
		.inst 0xd503415f                // msr dit, #1
	Lenter_barrier:
		stp {was}, {field}, [sp, #{ditAndField}]
		tbz {bits}, #{hasSB}, Lenter_dsb
		.inst 0xd50330ff                // sb
		b Lnext
	Lenter_dsb:
		dsb nsh
		isb
		b Lnext`)
}

func dispatchA64(f *file) {
	next := func(field string) {
		unit(f, "field="+field, "Reads the next instruction to x4, sets x0 = &d, x1 = &a, x2 = &b, x3 = n, w5 = code, and branches",
			"on the code, numbered as enum code in machine.h. Each field has a copy that knows its units.")
		asm(f, `
		Lnext{field}:
			ldr {op}, [{pc}], #8
			ubfx {d}, {op}, #16, #16
			ubfx {a}, {op}, #32, #16
			lsr {b}, {op}, #48
			ubfx {n}, {op}, #8, #8
			and {code}, {w:op}, #255
			add {d}, {mem}, {d}, lsl #3
			add {a}, {mem}, {a}, lsl #3
			add {b}, {mem}, {b}, lsl #3`)
		// The ends of the tree (the code before SET; REPEAT and NEXT) lead to Lcommon, and so do all codes beyond them.
		tree(f, code("SET")-1, code("NEXT"), func(c int) string {
			if c < code("SET") || c >= code("REPEAT") {
				return "Lcommon"
			}
			return "L" + codes[c] + field
		})
	}
	next("384")
	next("384w")
	ifSVE(f, func() {
		next("384s")
		next("521s")
	})
	next("521")
	unit(f, "start=x0 turns=x3 field=x9", "The instructions that all fields share; REPEAT and NEXT. Shared units end at Lnext,",
		"which looks up the field. All fields have TWICE and STEP, and all but words384 PLUS and MINUS.")
	// byField goes on at the label for the field, and below for P-384 in NEON.
	byField := func(label string) {
		f.let("label", label, "neon521", neon521Is, "sve384", sve384Is)
		f.ops("ldr {field}, [sp, #{frameField}]", "tbnz {field}, #2, {label}384w", "cmp {field}, #{neon521}", "b.eq {label}521")
		ifSVE(f, func() { f.ops("cmp {field}, #{sve384}", "b.eq {label}384s", "b.hi {label}521s") })
	}
	f.line("Lcommon:")
	for _, name := range []string{"REPEAT", "NEXT", "TWICE"} {
		f.op("cmp {code}, #%d", code(name))
		f.op("b.eq L%s", name)
	}
	f.op("b.hi LSTEP")
	tree(f, 0, code("SET")-1, func(c int) string { return "L" + codes[c] })
	f.line("LSTEP:")
	f.op("cmp {code}, #%d", code("STEP"))
	f.op("b.hi LPLUS")
	byField("LSTEP")
	f.op("b LSTEP384")
	f.line("LPLUS:")
	f.op("cmp {code}, #%d", code("PLUS"))
	f.op("b.lo Lunknown")
	f.op("cmp {code}, #%d", code("LESS"))
	f.ops("b.hi Lbeyond", "ldr {field}, [sp, #{frameField}]", "tbnz {field}, #2, Lunknown", "b.ne LPLUS_field")
	ifSVE(f, func() { f.ops("cmp {field}, #{sve384}", "b.eq Lminus384s") })
	f.ops("cbz {field}, Lminus384", "b Lunknown")
	f.line("LPLUS_field:")
	f.ops("cmp {field}, #{neon521}", "b.eq LPLUS521")
	ifSVE(f, func() { f.ops("cmp {field}, #{sve384}", "b.eq LPLUS384s", "b.hi LPLUS521s") })
	f.op("b LPLUS384")
	f.line("Lbeyond:")
	f.op("cmp {code}, #%d", code("TIMES"))
	f.ops("b.ls Lroutine", "b Lunknown")
	f.line("LTWICE:")
	byField("LTWICE")
	f.op("b LTWICE384")
	asm(f, `
	Lunknown:
		brk #1
	LREPEAT:
		sub {turns}, {n}, #1
		stp {pc}, {turns}, [sp, #{frameLoop}]
		b Lnext
	LNEXT:
		ldp {start}, {turns}, [sp, #{frameLoop}]
		cbz {turns}, Lnext
		mov {pc}, {start}
		sub {turns}, {turns}, #1
		str {turns}, [sp, #{frameTurns}]
	Lnext:`)
	byField("Lnext")
	f.op("b Lnext384")
}

func leaveA64(f *file) {
	unit(f, "status=x0 was=x30 left=x1",
		"END. If n is not 0 it clears the registers and flags, then slots, digits and scratch, then the frame and 16 KiB, or what CHOICE says, below",
		"it, where a signal and its handler have their frames (chapter 13). movi clears the whole register of SVE,",
		"and p0 is constant. The programs clear the elements (multiple in curve.c). x27 to x30 take the caller's values",
		"again, and x30 holds the old DIT until then. hint #29 is autiasp.")
	f.let("choice", 8*layout("CHOICE"))
	asm(f, `
	LEND:
		ldr {status}, [sp, #{frameOK}]
		ldr {was}, [sp, #{frameDIT}]
		add {status}, {status}, #1      // 0 if ok
		cbz {n}, Lreturn
		mov {pc}, #4                    // pages
		subs {n}, {n}, #2
		b.lo Lcounted
		ldr x9, [{mem}, #{choice}]
		lsl {n}, {n}, #3
		lsr {n}, x9, {n}
		ands {n}, {n}, #255
		csel {pc}, {pc}, {n}, eq
	Lcounted:
		lsl {pc}, {pc}, #7`)
	for i := range 32 {
		f.op("movi v%d.16b, #0", i)
	}
	for _, r := range xs(1, 25) {
		f.op("mov %s, #0", r)
	}
	if fieldAt%64 != 0 || frameSize%32 != 144%32 {
		panic("the loops would leave a rest")
	}
	f.let("memory", fieldAt/64, "stack", (frameSize-144)/32)
	asm(f, `
		cmp {left}, #0                  // the flags
		mov {left}, #{memory}
	Lclear_memory:
		stp q0, q0, [{mem}], #32
		stp q0, q0, [{mem}], #32
		sub {left}, {left}, #1
		cbnz {left}, Lclear_memory
		sub sp, x29, #144
		add {left}, {pc}, #{stack}
	Lclear_stack:                       // on Apple's M4, pairs that lie across 32 bytes slow the next call down
		str q0, [sp, #-32]!
		str q0, [sp, #16]
		sub {left}, {left}, #1
		cbnz {left}, Lclear_stack
	Lreturn:
		tbnz {was}, #0, Lreturn_kept    // −1: DIT was left alone; it reads as bit 24 only
		msr {dit}, {was}
	Lreturn_kept:`)
	saved(f, "ld")
	for _, r := range append(xs(19, 10), keptVectors...) { // their places are below sp from here on
		f.op(".cfi_restore %s", r)
	}
	asm(f, `
		mov sp, x29
		ldp x29, x30, [sp], #16
		.cfi_def_cfa sp, 0
		.cfi_restore x29
		.cfi_restore x30
		hint #29
		.cfi_negate_ra_state
		ret`)
}

// numbersA64 writes the instructions on numbers of nine words, but for INVERT and DIGITS.
func numbersA64(f *file) {
	t, u := xs(5, 10), xs(15, 9)
	unit(f, "ok=x0 or="+t[0], "CHECK: fastp_check in machine.c.")
	f.line("LCHECK:")
	words(f, "ld", t[:9], "{a}", 0)
	words(f, "ld", u, "{b}", 0)
	chain(f, "sub", u, t, u)
	for _, r := range t[1:9] {
		f.op("orr {or}, {or}, %s", r)
	}
	asm(f, `
		ldr {ok}, [sp, #{frameOK}]
		ccmp {or}, #0, #4, cc           // ne if a < b and a is not zero
		csel {ok}, {ok}, xzr, ne
		str {ok}, [sp, #{frameOK}]
		b Lnext`)

	unit(f, "to=x0 from=x1 byte=x5 mask=x6", "LOAD and STORE: fastp_set_bytes in modulus.c, fastp_store in machine.c.",
		"The low bytes of a word alone could pass for an address (see digit in machine.h), so they come last.")
	f.line("LLOAD:")
	words(f, "st", zeros(9), "{d}", 0)
	asm(f, `
		sub {from}, {a}, {mem}          // 8 times the number of the input
		add {from}, {from}, #{frameIn}
		ldr {from}, [sp, {from}]
		add {from}, {from}, {op}, lsr #48
		mov {mask}, #-1
		b Lreverse
	LSTORE:
		ldr {to}, [sp, #{frameOut}]
		ldr {mask}, [sp, #{frameOK}]
		ubfx {byte}, {op}, #16, #16
		add {to}, {to}, {byte}
	Lreverse:                           // n bytes in reverse order, under the mask; high addresses first
		cbz {n}, Lnext
		sub {n}, {n}, #1
		ldr b31, [{from}], #1
		umov {w:byte}, v31.b[0]
		and {w:byte}, {w:byte}, {w:mask}
		strb {w:byte}, [{to}, {n}]
		b Lreverse`)

	unit(f, "", "WADD: fastp_add in modulus.c.")
	f.line("LWADD:")
	words(f, "ld", t[:9], "{a}", 0)
	words(f, "ld", u, "{b}", 0)
	chain(f, "add", t[:9], t, u)
	words(f, "st", t[:9], "{d}", 0)
	f.op("b Lnext")

	unit(f, "by=x25 inv=x26", "WMUL: fastp_mul in modulus.c. It keeps t < 2m in x5 to x14, and adds rows of nine products",
		"whatever the size of m. Within a turn t < 2^65·m < 2^640 fits ten words. The products overwrite the factor, so it is",
		"loaded once for their low and once for their high halves.")
	row := func(from string) { // t += from·by
		words(f, "ld", u, from, 0)
		for _, r := range u {
			f.op("mul %s, %[1]s, {by}", r)
		}
		chain(f, "add", t, t, append(u[:9:9], "xzr"))
		words(f, "ld", u, from, 0)
		for _, r := range u {
			f.op("umulh %s, %[1]s, {by}", r)
		}
		chain(f, "add", t[1:], t[1:], u)
	}
	f.line("LWMUL:")
	for _, r := range t {
		f.op("mov %s, #0", r)
	}
	f.op("ldr {inv}, [{b}, #72]")
	f.line("LWMUL_row:")
	f.op("ldr {by}, [{a}], #8")
	row("{d}")
	f.op("mul {by}, %s, {inv}", t[0])
	row("{b}")
	for i := range 9 {
		f.op("mov %s, %s", t[i], t[i+1])
	}
	f.op("mov %s, #0", t[9])
	f.ops("sub {n}, {n}, #1", "cbnz {n}, LWMUL_row", "b Lreduce")

	unit(f, "", "REDUCE: fastp_reduce in modulus.c. Other units enter at Lreduce with the number in x5 to x13.")
	f.line("LREDUCE:")
	words(f, "ld", t[:9], "{a}", 0)
	f.line("Lreduce:")
	words(f, "ld", u, "{b}", 0)
	chain(f, "sub", u, t, u)
	for i, r := range u {
		f.op("csel %s, %s, %[1]s, cc", r, t[i])
	}
	words(f, "st", u, "{d}", 0)
	f.op("b Lnext")
}

func digitsA64(f *file) {
	unit(f, "lo=x5 top=x6 shift=x7 ones=x8 spread=x9 below=x10 end=x11 place=x12 signs=x13 t=x14 s=x15 kept=x16",
		"DIGITS: fastp_digits and four in machine.c, four columns in a word, for top − lo < 15. lo and top become the bit",
		"positions n·lo and n·top. lo stays while top moves with the columns: by less than n, so the inner loop ends at the",
		"same tooth. Each tooth gives four bits, one for each column.")
	asm(f, `
	LDIGITS:
		ubfx {d}, {op}, #16, #16
		add {d}, {mem}, {d}, lsl #1
		add {d}, {d}, #{digitsAt}
		ubfx {lo}, {op}, #48, #8
		lsr {top}, {op}, #56
		sub {shift}, {top}, {lo}
		mul {lo}, {lo}, {n}
		mul {top}, {top}, {n}
		mov {ones}, #0x1000100010001
		mov {spread}, #0x8001
		movk {spread}, #0x4000, lsl #16
		movk {spread}, #0x2000, lsl #32
		lsl {below}, {ones}, {shift}
		sub {below}, {below}, {ones}    // the bits below the top tooth
		add {end}, {d}, {n}, lsl #1
		ldr {kept}, [{end}]             // the last word may reach into these digits
	LDIGITS_four:
		mov {place}, {top}
		mov {signs}, #0
	LDIGITS_tooth:
		lsr {t}, {place}, #3
		and {s}, {place}, #7
		ldr s31, [{a}, {t}]
		umov {w:t}, v31.s[0]
		lsr {t}, {t}, {s}
		and {t}, {t}, #15
		mul {t}, {t}, {spread}          // bit i of the four moves to bit 16i
		and {t}, {t}, {ones}
		orr {signs}, {t}, {signs}, lsl #1
		sub {place}, {place}, {n}
		cmp {place}, {lo}               // with signs: the place falls below zero if lo is zero
		b.ge LDIGITS_tooth
		lsr {t}, {signs}, {shift}
		bic {t}, {ones}, {t}            // 1 where the top tooth is negative
		lsl {s}, {t}, #16
		sub {s}, {s}, {t}               // as a mask
		eor {signs}, {signs}, {s}
		and {signs}, {signs}, {below}
		orr {signs}, {t}, {signs}, lsl #1
		orr {signs}, {signs}, {ones}, lsl #15 // no address: see digit in machine.h
		str {signs}, [{d}], #8
		add {top}, {top}, #4
		cmp {d}, {end}
		b.lo LDIGITS_four
		str {kept}, [{end}]
		b Lnext`)
}
