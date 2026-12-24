package main

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/build"
	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// x86 instructions are written with avo, which checks them against the forms that it has (but see other). Its passes and its printer
// are not used: registers are chosen here, and the text has to serve C and Rust.

// withAvo gives f the methods that write instructions.
func (f *file) withAvo() *file {
	f.Context = build.NewContext()
	f.Function("text")
	return f
}

func x86File() *file { return new(file).withAvo() }

// take removes the instructions that are not yet written.
func (f *file) take() []*ir.Instruction {
	if f.Context == nil {
		return nil
	}
	text, err := f.Result()
	if err != nil {
		panic(err.Error())
	}
	body := text.Functions()[0]
	list := body.Instructions()
	require(len(text.Sections) == 1 && len(list) == len(body.Nodes), "of avo, only instructions are printed")
	body.Nodes = nil
	return list
}

// flush writes them.
func (f *file) flush() {
	for _, i := range f.take() {
		f.put(i, "")
	}
}

// put writes an instruction with a remark beside it.
func (f *file) put(i *ir.Instruction, remark string) {
	f.flush()
	if p := f.piece; p != nil {
		p.list, p.notes = append(p.list, &held{Instruction: i, remark: remark, notes: p.notes}), nil
		return
	}
	if f.follow != nil {
		f.follow(i)
		return
	}
	f.supported(i)
	f.line("\t%s", beside(f.carried(f.immediate(i)), valued(i, remark)))
}

// maskOf stands for a constant of a mask register, which avo takes from memory alone.
func maskOf(x uint64) Mem {
	maskWords = append(maskWords, x)
	return NewDataAddr(masksAt, 8*(len(maskWords)-1))
}

var maskWords []uint64
var masksAt = NewStaticSymbol("masks")

// immediate writes a constant for a mask register to AX, and returns what is left to do. Masks decide on loads, and a
// loaded one could be a stale word from the queue of stores (x86.go). An order moves both instructions as one.
func (f *file) immediate(i *ir.Instruction) string {
	steps := viaAX(i)
	for _, first := range steps[:len(steps)-1] {
		f.line("\t%s", first)
	}
	return steps[len(steps)-1]
}

func viaAX(i *ir.Instruction) []string {
	if !strings.HasPrefix(i.Opcode, "KMOV") {
		return []string{gnu(i)}
	}
	at, loads := i.Operands[0].(Mem)
	if !loads {
		return []string{gnu(i)}
	}
	require(at.Symbol == masksAt, "a mask from memory")
	move, ax := "movl", "%eax"
	if i.Opcode == "KMOVQ" {
		move, ax = "movq", "%rax"
	}
	return []string{fmt.Sprintf("%s $%#x, %s", move, maskWords[at.Disp/8], ax),
		fmt.Sprintf("%s %s, %s", strings.ToLower(i.Opcode), ax, register(i.Operands[1].(Register)))}
}

// carriers are the vector registers through which units on numbers load their words. The prefetcher of Granite and
// Emerald Rapids follows what lies ahead of a load to a general register, at the stride that any load with the same
// ten bits of address has left (apart in x86.go); a load to a vector register it lets be.
var carriers = map[string]string{"check": "%xmm15", "reduce": "%xmm15", "wmul": "%xmm15", "join52": "%xmm0",
	"invert128": "%xmm0", "ifma384rows": "%xmm4", "ifma384divide": "%xmm0", "ifma521divide": "%xmm0"}

var wordLoad = regexp.MustCompile(`^(movq|sbbq|cmovc|imulq|mulxq) ([^,(]*\([^)]*\))(, .*)?, (%r\w+)$`)

// carried writes the load of such an instruction, for CX unless it is a move, and returns what is left to do.
func (f *file) carried(text string) string {
	m, x := wordLoad.FindStringSubmatch(text), carriers[f.unit]
	if m == nil || x == "" || strings.Contains(text, "rip") {
		return text
	}
	f.line("\tvmovq %s, %s", m[2], x)
	if m[1] == "movq" {
		return fmt.Sprintf("vmovq %s, %s", x, m[4])
	}
	require((m[1] == "mulxq") == (m[4] == "%rcx"), "no register for "+text)
	f.line("\tvmovq %s, %%rcx", x)
	return fmt.Sprintf("%s %%rcx%s, %s", m[1], m[3], m[4])
}

// The extensions, by avo's names, that FASTP_MULX and FASTP_IFMA promise (c/fastp.h).
var withMULX = strings.Fields("ADX AVX AVX2 BMI BMI2 CMOV")
var withIFMA = strings.Fields("AVX512F AVX512DQ AVX512BW AVX512VL AVX512IFMA AVX512VBMI2 PRFCHW")

// supported stops the generator unless all cores that run the text have the instruction.
func (f *file) supported(i *ir.Instruction) {
	ok := true
	for _, x := range i.ISA {
		ok = ok && (slices.Contains(withMULX, x) || f.forIFMA && slices.Contains(withIFMA, x) || x == "FMA3" && strings.Contains(f.unit, "open"))
	}
	ok = ok || i.Opcode == "LFENCE" || i.Opcode == "PREFETCHT1" || i.Opcode == "PREFETCHT0" // of SSE, which is otherwise not used
	for _, r := range i.Registers() {
		ok = ok && (f.forIFMA || r.(Physical).PhysicalIndex() < 16)
	}
	if !ok {
		panic("not on all cores: " + gnu(i))
	}
}

// others has what avo lacks, with extensions: LEAL is the form without a base, and ENDBR64 a nop on older cores.
var others = map[string][]string{"ENDBR64": nil, "LEAL": nil, "PREFETCHW": {"PRFCHW"}}

// other writes one of them. It reads the first operand and writes the second.
func (f *file) other(name string, operands ...Op) {
	extensions, found := others[name]
	require(found, "others lacks "+name)
	read := min(1, len(operands))
	f.Instruction(&ir.Instruction{Opcode: name, Operands: operands, Inputs: operands[:read], Outputs: operands[read:], ISA: extensions})
}

// to is a label of the current unit, and unitAt the label of a unit.
func (f *file) to(label string) LabelRef { return LabelRef("L" + f.unit + "_" + label) }
func unitAt(name string) LabelRef        { return LabelRef("L" + name) }

// onLine writes a label at the start of a cache line. A jump passes the padding, which assemblers would fill with
// different nops.
func (f *file) onLine(label string) {
	f.JMP(f.to(label))
	f.line("\t.p2align 6, 0xcc")
	f.label(label)
}

// xmm, y and zmm are vector registers by number.
func xmm(i int) VecPhysical { return Vector.Lookup(Index(i), S128).(VecPhysical) }
func y(i int) VecPhysical   { return Vector.Lookup(Index(i), S256).(VecPhysical) }
func zmm(i int) VecPhysical { return Vector.Lookup(Index(i), S512).(VecPhysical) }

// kreg is mask register i.
func kreg(i int) Register { return Opmask.Lookup(Index(i), S64) }

// byteAt is the address so many bytes behind base, and at that of word i. ptr is base itself, printed without an offset.
func byteAt(offset int, base Register) Mem { return Mem{Base: base, Disp: offset} }
func at(i int, base Register) Mem          { return byteAt(8*i, base) }
func ptr(base Register) Mem                { return Mem{Base: base, Scale: 1} }

// imm8 is a number of eight bits without a sign, which gnu prints in decimal.
func imm8[T ~int | ~int64 | ~uint64](n T) I8 {
	require(0 <= n && n < 256, "not a byte")
	return I8(n)
}

// imm32 is I32 for a number that the compiler does not check.
func imm32(n int) I32 {
	require(int(int32(n)) == n, "not 32 bits")
	return I32(n)
}

// codeAt is the address of a label.
func codeAt(label LabelRef) Mem { return NewDataAddr(Symbol{Name: string(label)}, 0) }
