package main

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The machine of c/machine.h for x86-64 with BMI1, BMI2, ADX and AVX2; supported refuses more outside the text for
// IFMA, and so does the assembler in check-cpus. Beside the usual rule, no branch or address from a secret, it keeps four
// that compiled code cannot (chapter 13):
//   - On Zen 3 and 4 a load that feeds an address or a jump can hand on another, secret word, and time follows it. So
//     addresses and counts stay in registers or come through vector registers (fetch), or a fence follows the load
//     (leave). Return addresses are loaded all the same, and rest on timing tests alone.
//   - On Ice Lake the time of a plain load can depend on the word stored. So loads into general registers have an
//     index (gnu adds one) or are part of the instruction that uses them.
//   - On Granite and Emerald Rapids a prefetcher watches each load instruction, and if its address moves by a constant
//     stride, takes the words ahead for addresses. So in loops over secret words, loads of eight bytes are unrolled,
//     become loads of sixteen (step), or do not move evenly (inwards in mulx384.go). A trained prefetcher can follow
//     unrolled ones too (wadd). Loads of single limbs of field elements to vector registers are the exception, in SET, GET, FILL, MULBY,
//     TWICE and STEP: the probe does not cover these words, timing tests do. Among them are the columns in STEP of
//     avx2, whose address steps; fastp_cpu gives avx2 to AMD's cores only. All this rests on measurements of this
//     text, see apart and check-gen.
//   - On Ice Lake the time of vector products can depend on their operands until all flags of MXCSR are set. As Intel
//     advises, enter sets them and leave restores them, with a fence on the side of the secrets.

// head is the comment at the top of the file.
func head(f *file) {
	f.line(`/* The machine of c/machine.h: for each field an entry, a loop that decodes and its units, then the units on numbers,
 * which all share, and the constants. Comments name registers as Go does (AX, X0, Y0, Z0). Behind means after, or at
 * higher addresses.
 *
 * R14 holds the memory and R15 the next instruction. A unit is called with DI = &d, SI = &a, DX = &b, CX = n,
 * R8 = &scratch, R11 = the instruction and, where it says so, a number in BX. It may change all registers but R14, R15,
 * SP and, with ifma, K0, which has PACE. For SCAN see table. Operands that are not addresses are read from R11 again.
 * Subroutines have contracts of their own.
 * The memory, in bytes: slots of %d from 0, digits from %d, scratch from %d, elements from %d; PACE is at %d.
 * The frame, in bytes from SP: tables %d, inputs %d and %d, output %d, ok %d, loop %d, turns %d, MXCSR %d and %d, the
 * caller's registers %d. A unit finds these 8 bytes higher.
 *
 * Forms that recur, the first four for the rules on loads in gen/x86.go (chapter 13):
 *   vmovq to X0, then to a register     loads an address, a count or the mask ok
 *   vmovdqu to X0, then vmovq           loads a word in a loop, sixteen bytes wide
 *   8(,%%rsi,1)                          is 8(%%rsi): moves from memory to general registers have an index
 *   trees of cmp and jb                 stand for tables of jumps
 *   xor of a register with itself       also clears CF and OF, where a chain of carries begins
 *   Lconstants+k, Lwide+k               are constants, printed beside the instruction that reads them
 *   {vex3}, .byte, gap                  make GNU as and LLVM write the same bytes on ELF (see apart, make check-bytes)
 * Shifts by zero come from loops of the generator, and serve nothing. */`,
		slot, digitsAt, scratchAt, fieldAt, 8*layout("PACE"), tables, inputs, inputs+8, output, ok, loop, turns, mxcsr, mxcsr+4, callers)
}

// An x86Field names the units for the instructions on elements. A name with +k gets the number k in BX.
type x86Field struct {
	name   string // the kind, then the curve
	avx512 bool
	narrow bool // nothing wider than 128 bits
	units  map[string]string
	write  func(*file)
}

var x86Fields []x86Field

// wordRoutines write routines of c/routines.h that need no AVX-512.
var wordRoutines []func(*file)

func init() {
	files["x86_64"] = func(f *file) {
		f.withAvo().unwind = "\t.cfi_endproc\n\t.cfi_startproc"
		head(f)
		f.line("\t.p2align 12\nLstart:") // gap counts from here
		slices.SortFunc(x86Fields, func(a, b x86Field) int { return strings.Compare(a.name, b.name) })
		for _, field := range x86Fields {
			kind, curve := field.name[:len(field.name)-3], field.name[len(field.name)-3:]
			f.line("\n#if !defined(FASTP_NO_%s) && !defined(FASTP_NO_ASM%s)", strings.ToUpper(strings.TrimSuffix(kind, "128")), curve)
			machine(f, field)
			field.write(f)
			if field.avx512 {
				aside(f, field)
			}
			f.line("L%s_last:", field.name)
			if !field.avx512 {
				aside(f, field)
			}
			f.line("\t.cfi_endproc\n#endif")
		}
		f.line("\t.cfi_startproc")
		f.begin("apart", "Padding that sets the distance between the fields and the shared units. It was chosen by a probe of the",
			"prefetcher of Granite Rapids, which tells loads by their places in the code (apart in gen/x86.go).")
		f.line("\t.skip %d, 0xcc", apart)
		for _, unit := range []func(*file){enter, common, leave, check, storeBytes, loadBytes, wadd, reduce, wmul, invert, digits, invert52, invert128, leaveNarrow} {
			unit(f)
		}
		f.line("Lconstants_last:") // the end of the units that all calls share
		for _, unit := range []func(*file){probe, ask, asks, plainUnits} {
			unit(f)
		}
		laneRoutines(f)
		for _, routines := range wordRoutines {
			routines(f)
		}
		f.line("#ifndef FASTP_NO_ASM384\n\t.cfi_endproc\n\tlate")
		open := x86Field{"open384", false, false, map[string]string{"BASE": "open384routine+0", "TIMES": "open384routine+1"}, nil}
		machine(f, open)
		aside(f, open)
		routineUnit(f, "open", 384)
		openRoutines(f)
		f.line("#endif")
		f.line("\t.cfi_endproc\n\n\trodata\n\t.p2align 3\nLconstants:")
		for _, x := range constants {
			f.line("\t.quad %#x", x)
		}
		f.line("\t.p2align 6\nLwide:")
		for x := range slices.Chunk(wideConstants, 4) {
			f.line("\t.quad %#x, %#x, %#x, %#x", x[0], x[1], x[2], x[3])
		}
	}
}

// apart is the distance, in bytes of padding, between the fields and the shared units. The prefetcher of Granite and
// Emerald Rapids tells loads by the low ten bits of their place in the code, so two that agree there make a stride
// together. At this distance a probe finds no word of a key or nonce followed, but in mulx called from Rust at a few places
// of the stack and where other code has trained the prefetcher: then only SSBD helps (chapter 13). That holds
// for the ELF build with all fields: the switches FASTP_NO_* move the units, and such builds were not probed.
const apart = 16 * 32

var constants []uint64
var constantsAt = NewStaticSymbol("Lconstants")

// word is the address of a constant, or of several in a row.
func word(x ...uint64) Mem {
	for i := 0; ; i++ {
		if i == len(constants) {
			constants = append(constants, x...)
		}
		if i+len(x) <= len(constants) && slices.Equal(constants[i:i+len(x)], x) {
			return NewDataAddr(constantsAt, 8*i)
		}
	}
}

// valued adds to a remark the words that the instruction reads from the constants.
func valued(i *ir.Instruction, remark string) string {
	for _, x := range i.Operands {
		m, ok := x.(Mem)
		if !ok || !m.Symbol.Static || i.Opcode == "LEAQ" || m.Symbol.Name == "Ldoubles" {
			continue
		}
		n := int(i.Operands[len(i.Operands)-1].(Register).Size() / 8)
		switch {
		case i.Opcode == "VBROADCASTI128":
			n = 2
		case i.Opcode == "VPMOVZXBD":
			n /= 4
		case i.Opcode[0] == 'K' || i.Opcode == "VMOVQ" || i.Opcode == "VPBROADCASTQ" || slices.Contains(i.Suffixes, "BCST"):
			n = 1
		}
		words := map[string][]uint64{"Lconstants": constants, "Lwide": wideConstants, "masks": maskWords}[m.Symbol.Name][m.Disp/8:][:n]
		return strings.TrimPrefix(remark+": "+strings.Trim(fmt.Sprintf("%#x", words), "[]"), ": ")
	}
	return remark
}

// The frame of a machine, in bytes: the arguments, all ones while no check has failed, where a loop starts and how many
// turns are to come, the caller's MXCSR and ours, and then the registers that the caller keeps.
const tables, inputs, output, ok, loop, turns, mxcsr, callers, frame = 0, 8, 24, 32, 40, 48, 56, 72, 120

var kept = []GPPhysical{R15, R14, R13, R12, RBP, RBX}

// local is a place in the frame, and called the same as a unit sees it: behind its return address.
func local(offset int) Mem  { return byteAt(offset, RSP) }
func called(offset int) Mem { return local(offset + 8) }

// The registers with the address of the next instruction, and with the one that runs.
var pc, instruction = R15, R11

// fetch loads an address or a count through a vector register.
func fetch(f *file, from Mem, to Register) {
	f.VMOVQ(from, X0)
	f.VMOVQ(X0, to)
}

// step loads a word in a loop, with the word behind it.
func step(f *file, from Mem, to Register) {
	f.VMOVDQU(from, X0)
	f.VMOVQ(X0, to)
}

// operand extracts the 16 bits of the instruction from bit at on.
func operand(f *file, at int, to GPPhysical) {
	f.RORXQ(imm8(at), instruction, to)
	f.MOVWLZX(to.As16(), to.As32())
}

// clear32 sets general registers to zero, and CF and OF with them.
func clear32(f *file, list ...GPPhysical) {
	for _, r := range list {
		f.XORL(r.As32(), r.As32())
	}
}

// ahead asks for the code between two labels, which a call from cold caches would wait for line by line.
func ahead(f *file, label string, ask func(Op), first, last LabelRef) {
	f.LEAQ(codeAt(first), RAX)
	f.line("\tmovl $((%s - %s + 63 + 127) >> 7), %%r10d", last, first) // first may lie within a line
	f.label(label)
	ask(ptr(RAX))
	ask(byteAt(64, RAX))
	f.SUBQ(I32(-128), RAX) // fits a byte, which 128 does not
	f.DECL(R10L)
	f.JNE(f.to(label))
}

// savedAt tells a debugger where the caller's registers are.
func savedAt(f *file, above int) {
	for i, r := range kept {
		f.line("\t.cfi_rel_offset %s, %d", register(r), above+callers+8*i)
	}
}

// machine writes what differs from field to field: the entry, and the loop that calls its units.
func machine(f *file, field x86Field) {
	for name := range field.units {
		code(name)
	}
	f.unit = field.name
	f.line("\n/* The machine for the field %s (gen/x86.go), with the arguments of the type machine in c/machine.h. */", field.name)
	f.line("\tgap 32\n\tgap 32") // up to 31 bytes of padding hold two such nops
	f.line("\tfunction fastp_run_%s\n\t.cfi_startproc", field.name)
	f.other("ENDBR64")
	f.SUBQ(imm8(frame), RSP)
	f.line("\t.cfi_def_cfa_offset %d", frame+8)
	fetch(f, at(layout("PACE"), RSI), R11)
	if field.write != nil {
		askForUnits(f, field)
	}
	enterAndRun(f, field)
}

// askForUnits is the beginning of a machine.
func askForUnits(f *file, field x86Field) {
	f.note("the first run of a call prefetches the code, if PACE has COLD")
	f.TESTL(imm32(layout("COLD")), R11L)
	f.JEQ(f.to("asked")) // all but the first run of a call
	if field.avx512 && !field.narrow {
		product8 := unitAt(field.name + "product8")
		f.TESTL(imm32(layout("NO_LOOPS")), R11L)
		f.JNE(f.to("lean_start"))
		f.note("Zen 5 does better if the lines come all the way")
		onZen(f, R11L)
		f.JNE(f.to("far"))
		ahead(f, "near", f.PREFETCHT0, f.to("next"), unitAt(field.name+"scan4"))
		ahead(f, "near_wide", f.PREFETCHT0, product8, unitAt(field.name+"step8"))
		ahead(f, "near_shared", f.PREFETCHT0, "Lenter", "Lpair4")
		f.JMP(f.to("asked"))
		f.label("far")
		ahead(f, "narrow", f.PREFETCHT1, f.to("next"), unitAt(field.name+"scan4"))
		f.note("the units on 512 bits if PACE has WIDE, else those that they replace")
		f.TESTL(imm32(layout("WIDE")), R11L)
		f.JNE(f.to("wide"))
		ahead(f, "four_ahead", f.PREFETCHT1, unitAt(field.name+"scan4"), product8)
		f.JMP(f.to("common_ahead"))
		f.label("wide")
		ahead(f, "ahead", f.PREFETCHT1, product8, unitAt(field.name+"step8"))
		f.label("common_ahead")
	} else {
		ahead(f, "ahead", f.PREFETCHT1, f.to("next"), f.to("last"))
	}
	if field.narrow {
		ahead(f, "shared", f.PREFETCHT1, "Lenter", "Lvectors")
		ahead(f, "inversion", f.PREFETCHT1, "Linvert128", "Lconstants_last")
	} else if field.avx512 {
		ahead(f, "shared", f.PREFETCHT1, "Lenter", "Linvert52")
		f.TESTL(imm32(layout("PAIRED")), R11L)
		f.JNE(f.to("paired"))
		ahead(f, "single_ahead", f.PREFETCHT1, "Linvert52", "Linvertpair")
		f.JMP(f.to("asked"))
		f.label("paired")
		ahead(f, "pair_ahead", f.PREFETCHT1, "Linvertpair", "Lpair8")
		f.TESTL(imm32(layout("WIDE_PAIR")), R11L)
		f.JEQ(f.to("narrow_pair"))
		ahead(f, "pair8_ahead", f.PREFETCHT1, "Lpair8", "Lpair4")
		f.JMP(f.to("asked"))
		f.label("narrow_pair")
		if field.name == "ifma384" {
			ahead(f, "pair4_ahead", f.PREFETCHT1, "Lpair384", "Linvert128")
		} else {
			ahead(f, "pair4_ahead", f.PREFETCHT1, "Lpair4", "Lpair384")
		}
	} else {
		ahead(f, "shared", f.PREFETCHT1, "Lenter", "Lvectors")
	}
	f.label("asked")
}

// aside has the parts of a machine that serve routines, away from the lines that other calls fetch.
func aside(f *file, field x86Field) {
	f.begin(field.name+"aside", "The machine goes on here for the codes from PLUS on, and begins here if PACE has NO_LOOPS.")
	f.unit = field.name
	f.line("\t.cfi_def_cfa_offset %d", frame+8)
	if field.avx512 && !field.narrow {
		f.label("lean_start")
		ahead(f, "lean", f.PREFETCHT1, f.to("next"), unitAt(field.name+"scan"))
		ahead(f, "lean_routines", f.PREFETCHT1, unitAt(field.name+"routine"), f.to("last"))
		ahead(f, "lean_probe", f.PREFETCHT1, "Lprobe", "Lahead")
		ahead(f, "lean_shared", f.PREFETCHT1, "Lenter", "Linvert")
		f.TESTL(imm32(layout("NO_INVERT")), R11L)
		f.JNE(f.to("asked"))
		ahead(f, "lean_inversion", f.PREFETCHT1, "Linvert", "Linvertpair")
		f.JMP(f.to("asked"))
	}
	savedAt(f, 0)
	f.label("beyond")
	dispatch(f, code("PLUS"), len(codes), func(name string) { execute(f, field, name) })
}

func enterAndRun(f *file, field x86Field) {
	if field.avx512 {
		f.note("PACE stays in K0, which no instruction can take as a mask")
		f.KMOVW(R11L, K0)
	}
	f.CALL(unitAt("enter"))
	savedAt(f, 0)
	f.label("next")
	f.note("the code to AX, n to CX, and the addresses")
	fetch(f, ptr(pc), instruction)
	f.ADDQ(imm8(8), pc)
	f.RORXQ(imm8(8), instruction, RCX)
	f.MOVBLZX(CL, ECX)   // n
	f.MOVBLZX(R11B, EAX) // the code
	for i, r := range []GPPhysical{RDI, RSI, RDX} {
		operand(f, 16+16*i, r)
		f.LEAQ(ptr(R14).Idx(r, 8), r)
	}
	f.LEAQ(scratch(0), R8)
	// The codes from MUL on are the frequent ones.
	set, mul := code("SET"), code("MUL")
	execute := func(name string) { execute(f, field, name) }
	f.CMPL(EAX, imm8(mul))
	f.JB(f.to("rare"))
	dispatch(f, mul, code("PLUS"), func(name string) {
		if name == codes[code("PLUS")-1] { // the codes beyond cost the others no step
			f.CMPL(EAX, imm8(code("PLUS")))
			f.JAE(f.to("beyond"))
		}
		execute(name)
	})
	f.label("rare")
	f.CMPL(EAX, imm8(set))
	f.JB(f.to("common"))
	dispatch(f, set, mul, execute)
	f.label("common")
	f.TESTL(EAX, EAX) // END, the only code below CHECK
	if field.avx512 {
		wide := map[bool][2]string{false: {"leave512", "invert52"}, true: {"leavenarrow", "invert128"}}[field.narrow]
		f.JEQ(unitAt(wide[0]))
		f.CMPL(EAX, imm8(code("INVERT")))
		f.JNE(f.to("others"))
		if !field.narrow {
			f.note("two secret ones in a row go together if PACE has PAIRED")
			f.KMOVW(K0, EAX)
			f.TESTL(imm32(layout("PAIRED")), EAX)
			f.JEQ(f.to("single"))
			fetch(f, ptr(pc), RAX)
			f.XORL(R11L, EAX)
			f.TESTL(U32(31<<27|0xffff), EAX)
			f.remark("the code, n and the passes")
			f.JNE(f.to("single"))
			f.TESTL(imm32(16), ECX)
			f.JNE(f.to("single"))
			f.CALL(unitAt("invertpair"))
			f.JMP(f.to("next"))
			f.label("single")
		}
		f.CALL(unitAt(wide[1]))
		f.JMP(f.to("next"))
		f.label("others")
	} else if field.name == "mulx384" {
		f.JEQ(unitAt("leave128"))
	} else {
		f.JEQ(unitAt("leave"))
	}
	f.CALL(unitAt("common"))
	f.JMP(f.to("next"))
	f.line("\tendfunction fastp_run_%s", field.name)
}

// dispatch is a tree of comparisons for the codes from lo to hi, since a table of jumps would be a load that feeds a
// jump.
func dispatch(f *file, lo, hi int, execute func(code string)) {
	if hi-lo == 1 {
		f.note("%s", codes[lo])
		execute(codes[lo])
		return
	}
	mid := (lo + hi) / 2
	below := fmt.Sprint("below", mid)
	f.CMPL(EAX, imm8(mid))
	f.JB(f.to(below))
	dispatch(f, mid, hi, execute)
	f.label(below)
	dispatch(f, lo, mid, execute)
}

// execute calls the unit for a code. A code without a unit in this field stops the process; one above the last runs as the last.
func execute(f *file, field x86Field, code string) {
	switch code {
	case "REPEAT":
		f.MOVQ(pc, local(loop))
		f.DECQ(RCX)
		f.MOVQ(RCX, local(turns))
		f.JMP(f.to("next"))
		return
	case "NEXT":
		fetch(f, local(turns), RCX)
		f.DECQ(RCX)
		f.JS(f.to("next"))
		f.MOVQ(RCX, local(turns))
		fetch(f, local(loop), pc)
		f.JMP(f.to("next"))
		return
	case "FILL":
		f.note("a moves up by b words for each turn to come")
		fetch(f, local(turns), RAX)
		f.SUBQ(R14, RDX)
		f.IMULQ(RDX, RAX)
		f.ADDQ(RAX, RSI)
	case "SCAN":
		f.CALL(unitAt("table"))
	}
	name, number, found := strings.Cut(field.units[code], "+")
	if name == "" {
		f.UD2()
		return
	}
	if found {
		k, err := strconv.Atoi(number)
		require(err == nil, "the number of "+name)
		f.MOVL(imm32(k), EBX)
	}
	routine := code == "BASE" || code == "TIMES"
	if routine {
		chosen(f, RAX)
	}
	f.CALL(unitAt(name))
	if routine && field.avx512 {
		fetch(f, at(layout("PACE"), R14), RAX)
		f.KMOVW(EAX, K0)
	}
	f.JMP(f.to("next"))
}

// chosen replaces CX by that byte of CHOICE.
func chosen(f *file, t GPPhysical) {
	fetch(f, at(layout("CHOICE"), R14), t)
	f.SHLL(imm8(3), ECX)
	f.SHRXQ(RCX, t, RCX)
	f.MOVBLZX(CL, ECX)
}

func enter(f *file) {
	f.begin("enter", "Fills the frame of the machine that calls it, and sets R14, R15 and MXCSR.")
	for i, r := range kept {
		f.MOVQ(r, called(callers+8*i))
	}
	savedAt(f, 8)
	f.MOVQ(RDX, called(tables))
	f.MOVQ(RCX, called(inputs))
	f.MOVQ(R8, called(inputs+8))
	f.MOVQ(R9, called(output))
	f.MOVQ(I32(-1), called(ok))
	f.MOVQ(RDI, called(loop))
	f.MOVQ(I32(0), called(turns))
	f.MOVQ(RDI, pc)
	f.MOVQ(RSI, R14)
	f.VSTMXCSR(called(mxcsr))
	f.note("all flags set, all exceptions masked, and a fence before the first secret (gen/x86.go)")
	f.MOVL(U32(0x1fbf), called(mxcsr+4))
	f.VLDMXCSR(called(mxcsr + 4))
	f.LFENCE()
	f.RET()
}

// common writes what the loops of all fields call.
func common(f *file) {
	f.begin("common", "Goes on to the unit for a code from CHECK to DIGITS.")
	dispatch(f, code("CHECK"), code("SET"), func(name string) {
		f.JMP(unitAt(strings.ToLower(name))) // words_x86.go
	})
	f.begin("table", "Reads the second word of SCAN, and sets DX = &digits, R9 = &table and R10 = entries.")
	f.note("from 8b bytes to 2b")
	f.SUBQ(R14, RDX)
	f.SHRQ(imm8(2), RDX)
	f.LEAQ(byteAt(digitsAt, R14).Idx(RDX, 1), RDX)
	fetch(f, called(tables), R9)
	fetch(f, ptr(pc), R10)
	f.ADDQ(imm8(8), pc)
	f.MOVL(R10L, EAX)
	f.LEAQ(ptr(R9).Idx(RAX, 8), R9)
	f.SHRQ(imm8(32), R10)
	f.RET()
}

// leave clears 16 KiB of stack, since a signal has its frame there: 11,012 bytes of state in a thread that has used AMX
// (chapter 13).
func leave(f *file) {
	f.begin("leave512", "END, reached by a jump from a machine. Unless n is 0 it clears the registers, the slots, digits and scratch, and",
		"16 KiB of stack, room for the frame of a signal. Programs clear the elements (multiple in c/curve.c).",
		"The machines without AVX-512 enter at Lleave.")
	require(fieldAt%64 == 0, "the loop over the slots would leave a rest")
	f.line("\t.cfi_def_cfa_offset %d", frame+8)
	savedAt(f, 0)
	f.line("#ifndef FASTP_NO_IFMA")
	f.TESTQ(RCX, RCX)
	f.JEQ(unitAt("leave"))
	f.note("these clear the whole registers")
	for i := 16; i < 32; i++ {
		f.VPXORD(xmm(i), xmm(i), xmm(i))
	}
	for i := range 8 {
		f.KXORW(kreg(i), kreg(i), kreg(i))
	}
	f.line("#endif\nLleave:")
	wipe(f, Y0, 32, true)
	f.label("out")
	f.VZEROUPPER()
	f.note("SP cannot be an index")
	f.MOVQ(RSP, RCX)
	for i, r := range slices.Backward(kept) {
		f.MOVQ(byteAt(callers+8*i, RCX), r)
	}
	f.note("a fence behind the last secret and these loads, then the caller's MXCSR")
	f.LFENCE()
	f.VLDMXCSR(local(mxcsr))
	f.LEAQ(local(frame), RSP)
	f.line("\t.cfi_def_cfa_offset 8")
	clear32(f, RCX)
	f.RET()
}

// leave128 lies among the units of its field, so that a cold call asks for it with them.
func leave128(f *file) {
	f.begin("leave128", "END without an instruction on 256 bits, for mulx on P-384 (chapter 11).")
	f.line("\t.cfi_def_cfa_offset %d", frame+8)
	savedAt(f, 0)
	wipe(f, X0, 16, true)
	f.JMP(unitAt("leave512_out"))
}

// leaveNarrow is leave512 without stores of 256 bits.
func leaveNarrow(f *file) {
	f.line("#ifndef FASTP_NO_IFMA")
	f.begin("leavenarrow", "END as at Lleave512, for ifma128.")
	f.line("\t.cfi_def_cfa_offset %d", frame+8)
	savedAt(f, 0)
	f.TESTQ(RCX, RCX)
	f.JEQ(unitAt("leave"))
	for i := 16; i < 32; i++ {
		f.VPXORD(xmm(i), xmm(i), xmm(i))
	}
	for i := range 8 {
		f.KXORW(kreg(i), kreg(i), kreg(i))
	}
	wipe(f, X0, 16, false)
	f.JMP(unitAt("leave512_out"))
	f.line("#endif")
}

// wipe makes the status and clears, by stores of so many bytes.
func wipe(f *file, zero Register, width int, routines bool) {
	f.note("the status: 1 + ok")
	f.MOVL(I32(1), EAX)
	f.ADDL(local(ok), EAX)
	f.TESTQ(RCX, RCX)
	f.JEQ(unitAt("leave512_out"))
	f.note("pieces below the first 16 KiB")
	f.XORL(R15L, R15L)
	if routines {
		f.SUBL(imm8(2), ECX)
		f.JB(f.to("counted"))
		chosen(f, RDX)
		f.SHLL(imm8(4), ECX)
		f.SUBL(imm8(16384/256-1), ECX)
		f.CMOVQCC(RCX, R15)
		f.label("counted")
	}
	for i := range 16 { // these clear the whole registers too
		f.VPXOR(xmm(i), xmm(i), xmm(i))
	}
	clear32(f, RBX, RDX, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13)
	f.MOVQ(RBX, local(ok))
	f.MOVL(imm32(fieldAt), ECX)
	f.label("slots")
	for i := width; i <= 64; i += width {
		f.VMOVDQU(zero, byteAt(-i, R14).Idx(RCX, 1))
	}
	f.SUBQ(imm8(64), RCX)
	f.JNE(f.to("slots"))
	f.MOVL(I32(16384/256-1), ECX)
	f.MOVQ(RSP, R14)
	f.line("\t.cfi_def_cfa_register %%r14")
	f.note("the stack pointer goes ahead, so that a signal now lands below")
	f.SUBQ(imm8(64), RSP)
	for i := 0; i < 64; i += width {
		f.VMOVDQU(zero, byteAt(i, RSP))
	}
	f.note("back up to the start of a cache line among these bytes: stores across two lines are slow")
	f.ADDQ(imm8(63), RSP)
	f.ANDQ(I32(-64), RSP)
	f.label("stack")
	f.SUBQ(I32(256), RSP)
	for at := 256 - width; at >= 0; at -= width {
		f.VMOVDQU(zero, byteAt(at, RSP))
	}
	f.DECL(ECX)
	f.JNE(f.to("stack"))
	f.note("the lowest bytes, so that all alignments clear the same")
	f.LEAQ(byteAt(-16384, R14), RSP)
	for at := 256 - width; at >= 0; at -= width {
		f.VMOVDQU(zero, byteAt(at, RSP))
	}
	if routines {
		f.TESTL(R15L, R15L)
		f.JEQ(f.to("cleared"))
		f.MOVL(R15L, ECX)
		f.SHLL(imm8(8), ECX)
		f.NEGQ(RCX)
		f.ADDQ(imm8(63), RSP)
		f.ANDQ(I32(-64), RSP)
		f.label("below")
		f.SUBQ(I32(256), RSP)
		for at := 256 - width; at >= 0; at -= width {
			f.VMOVDQU(zero, byteAt(at, RSP))
		}
		f.DECL(R15L)
		f.JNE(f.to("below"))
		f.LEAQ(byteAt(-16384, R14).Idx(RCX, 1), RSP)
		for at := 256 - width; at >= 0; at -= width {
			f.VMOVDQU(zero, byteAt(at, RSP))
		}
		clear32(f, RCX)
		f.label("cleared")
	}
	f.MOVQ(R14, RSP)
	f.line("\t.cfi_def_cfa_register %%rsp")
}
