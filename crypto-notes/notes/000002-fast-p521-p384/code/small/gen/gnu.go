package main

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// gnu prints avo's instructions for the GNU assembler: operands keep their order, but for CMP. Beside names and the
// choice among encodings it changes one thing, see indexed. A slip here makes other instructions than meant, which
// tests and proofs of the output would meet; gnu_test.go has the forms. Where GNU as and LLVM choose different bytes,
// the text decides, since the probe (apart in x86.go) and the proofs hold for one set alone. check-bytes tests this.

var (
	renamed = map[string]string{"JEQ": "je", "JGT": "jg", "JCC": "jae",
		"MOVBLZX": "movzbl", "MOVWLZX": "movzwl", "MOVBQSX": "movsbq", "CMOVQLT": "cmovl", "IMUL3Q": "imulq",
		"CMOVQEQ": "cmove", "CMOVQNE": "cmovne", "CMOVQCS": "cmovc", "CMOVQCC": "cmovnc", "CMOVQMI": "cmovs"}
	general = strings.Fields("ax cx dx bx sp bp si di") // by number
)

func register(r Register) string {
	n, size := int(r.(Physical).PhysicalIndex()), r.Size()
	switch {
	case r.Kind() == KindOpmask:
		return fmt.Sprint("%k", n)
	case r.Kind() == KindVector:
		return fmt.Sprint(map[uint]string{16: "%xmm", 32: "%ymm", 64: "%zmm"}[size], n)
	case n >= 8:
		return fmt.Sprint("%r", n, map[uint]string{4: "d", 2: "w", 1: "b"}[size])
	case r.Mask() == S8H.Mask():
		panic("a high byte")
	case size == 1:
		return "%" + strings.TrimSuffix(general[n], "x") + "l"
	}
	return "%" + map[uint]string{8: "r", 4: "e"}[size] + general[n]
}

// number prints signed constants in decimal, I8 as a byte (see imm8), and the others in hexadecimal.
func number(x Constant) string {
	switch x := x.(type) {
	case I8:
		return fmt.Sprint("$", uint8(x))
	case I32:
		return fmt.Sprint("$", int32(x))
	case U8, U32, U64:
		return fmt.Sprintf("$0x%02x", x)
	}
	panic("a constant of another type")
}

func address(m Mem, indexed bool) string {
	offset, base := fmt.Sprint(m.Disp), ""
	for _, r := range Registers(m) {
		require(r == StaticBase || IsR64(r), "an address has registers of 64 bits")
	}
	switch {
	case m.Symbol.Name != "" && (m.Index != nil || !m.Symbol.Static && m.Disp != 0):
		panic("more than a symbol: " + m.Asm())
	case m.Symbol.Static: // constants
		return m.Symbol.Name + "+" + offset + "(%rip)"
	case m.Symbol.Name != "":
		return m.Symbol.Name + "(%rip)"
	case m.Disp == 0 && m.Scale != 0: // see ptr
		offset = ""
	}
	if m.Index == nil && indexed {
		m.Base, m.Index, m.Scale = nil, m.Base, 1
	}
	require(m.Index != RSP, "SP as an index")
	if m.Base != nil {
		base = register(m.Base)
	}
	if m.Index == nil {
		return fmt.Sprintf("%s(%s)", offset, base)
	}
	return fmt.Sprintf("%s(%s,%s,%d)", offset, base, register(m.Index), m.Scale)
}

// indexed says whether operand k is the source of a MOV. Such a load gets its base as an index, since on Ice Lake the
// time of a load without one can depend on the word stored (chapter 13).
func indexed(i *ir.Instruction, k int) bool {
	return strings.HasPrefix(i.Opcode, "MOV") && k < len(i.Operands)-1
}

// plainLoad matches what must not be printed: a pop, or a move to a general register from an address without an index
// (which indexed already prevents).
var plainLoad = regexp.MustCompile(`^(pop|mov\w* [^,$%]*\(%r(\d+|[a-ds][xpi]|di)\), %[re])`)

// steppedLoad matches one form of what a loop must leave to step: a load of eight bytes at a base and an index, as
// first operand, but in the frame. Other forms, moving bases and broadcasts are checked by reading only.
var steppedLoad = regexp.MustCompile(`^([^lpv]\w*q|cmov\w+|vmovq|vpmovzxwq) [^,%]*\(%r([^s]\w*|si),%\w+,\d\), %`)

// zeroIndex matches the loads of multiply in words384x.go, whose index is zero (TestCodeOfLines384 begins with noise in it).
var zeroIndex = regexp.MustCompile(`^movq -?\d*\(%r(si|cx),%r(bp|10),1\), %rdx$`)

// swappable matches what LLVM would encode shorter, by other bytes than GNU as, unless told not to.
var swappable = regexp.MustCompile(`^v(p(add|mul|and|or|xor)\w*|(add|mul|xor)pd) %[xy]mm(8|9|1[0-5]), %[xy]mm[0-7], %[xy]mm(\d|1[0-5])$`)

func gnu(i *ir.Instruction) string {
	name, mask, last := i.Opcode, "", len(i.Operands)-1
	var out []string
	for k, x := range i.Operands {
		switch x := x.(type) {
		case Constant:
			if b, ok := x.(I8); ok && b < 0 && name[0] != 'V' {
				panic("a byte that would be extended by its sign")
			}
			out = append(out, number(x))
		case LabelRef:
			out = append(out, string(x))
		case Mem:
			a := address(x, indexed(i, k))
			if slices.Contains(i.Suffixes, "BCST") { // of a word of eight bytes
				a += fmt.Sprintf("{1to%d}", i.Operands[last].(Register).Size()/8)
			}
			out = append(out, a)
		case Register:
			if IsK(x) && name[0] == 'V' && k == last-1 { // the mask of the result
				mask = "{" + register(x) + "}"
			} else {
				out = append(out, register(x))
			}
		default:
			panic("an operand of another type")
		}
	}
	for _, suffix := range i.Suffixes {
		if suffix == "Z" { // zeroes the lanes outside the mask
			mask += "{z}"
		} else if suffix != "BCST" {
			panic("the suffix " + suffix)
		}
	}
	if strings.HasPrefix(name, "CMP") { // Go has the operands in the order of the subtraction
		out[0], out[1] = out[1], out[0]
	}
	if (name == "SHLQ" || name == "SHRQ") && len(out) == 3 {
		name = name[:3] + "DQ"
	}
	if r, ok := renamed[name]; ok {
		name = r
	}
	text := strings.TrimSpace(strings.ToLower(name) + " " + strings.Join(out, ", ") + mask)
	if swappable.MatchString(text) && name != "VPANDQ" { // which has no VEX form
		text = "{vex3} " + text
	}
	if text == "xchgq %rdi, %r12" { // LLVM and GNU as choose different encodings
		text = ".byte 0x49, 0x87, 0xfc /* " + text + " */"
	}
	if i.Opcode[0] == 'J' || i.Opcode == "CALL" {
		_, direct := i.Operands[0].(LabelRef)
		require(direct, "an indirect jump: "+text)
	}
	if plainLoad.MatchString(text) {
		panic("a plain load: " + text)
	}
	if steppedLoad.MatchString(text) && !zeroIndex.MatchString(text) {
		panic("a stepped load: " + text)
	}
	if strings.HasPrefix(text, "cmov") && strings.Contains(text, "(") {
		panic("a conditional move from memory: " + text)
	}
	return text
}
