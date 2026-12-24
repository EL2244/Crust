// Command gen writes the assembly files. Run it from the directory above, where it reads c/, as go run ./gen [directory].
// The tests have to run there too (make check-gen), which go test ./gen does not do.
package main

import (
	"bytes"
	"fmt"
	numbers "go/constant"
	"go/token"
	"go/types"
	"log"
	"os"
	"path"
	"regexp"
	"runtime"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/build"
	"github.com/mmcloughlin/avo/ir"
)

// A file collects lines of assembly. Instructions for x86-64 are calls of avo (avo.go), those for AArch64 text with
// names, which goes through op and print.
type file struct {
	written        bytes.Buffer
	*build.Context                       // of avo, for x86
	follow         func(*ir.Instruction) // takes its instructions in place of gnu, if set
	forIFMA        bool                  // within text that FASTP_NO_IFMA leaves out
	print          func(f *file, op string) string
	unit           string // the prefix of labels
	unwind         string // directives between units
	names          map[string]string
	piece          *piece // of instructions that wait for their order
	parts          *parts // of instructions that are to be moved, which take the notes
}

// op writes one instruction. What follows // is a remark, printed beside it.
func (f *file) op(format string, args ...any) {
	text := fmt.Sprintf(format, args...)
	if f.parts != nil {
		f.print(f, text) // which keeps it, with the remark
		return
	}
	text, remark, _ := strings.Cut(text, " // ")
	f.remarked(text, remark)
}

// remarked writes an instruction, or a few lines of them, with a remark beside each.
func (f *file) remarked(text, remark string) {
	for _, op := range strings.Split(text, "\n\t") {
		f.line("\t%s", beside(f.print(f, op), remark))
	}
}

func beside(op, remark string) string {
	if remark == "" {
		return op
	}
	return fmt.Sprintf("%-40s /* %s */", op, remark)
}

// ops writes several instructions.
func (f *file) ops(list ...string) {
	for _, op := range list {
		f.op("%s", op)
	}
}

// line writes a comment or a directive. A comment must not name FASTP_NO_IFMA, which sets forIFMA.
func (f *file) line(format string, args ...any) {
	f.flush()
	require(f.piece == nil, "a label or directive in a piece")
	text := fmt.Sprintf(format, args...)
	f.forIFMA = strings.Contains(text, "FASTP_NO_IFMA") || f.forIFMA && !strings.Contains(text, "#endif")
	f.written.WriteString(text + "\n")
}

// String is the text so far.
func (f *file) String() string {
	f.flush()
	return f.written.String()
}

// let names registers, addresses or numbers for print, in pairs of a name and what it stands for. Names last to the
// end of the unit.
func (f *file) let(pairs ...any) {
	for i := 0; i < len(pairs); i += 2 {
		f.names[pairs[i].(string)] = fmt.Sprint(pairs[i+1])
	}
}

// label writes a label of the current unit.
func (f *file) label(name string) { f.line("L%s_%s:", f.unit, name) }

// note writes a comment on the instructions behind it.
func (f *file) note(format string, args ...any) {
	if f.piece != nil {
		f.flush()
		f.piece.notes = append(f.piece.notes, fmt.Sprintf(format, args...))
		return
	}
	if f.parts != nil {
		f.parts.note(fmt.Sprintf(format, args...))
		return
	}
	f.line("\t/* "+format+" */", args...)
}

// heading is a note that those after it are parts of.
func (f *file) heading(text string) {
	if f.parts != nil {
		f.parts.heading(text)
		return
	}
	f.note("%s", text)
}

// A part is a run of instructions that a schedule moves among others. Its note is "tag: what it does". The note is
// printed above the first of them, and the tag beside each.
type part struct {
	tag, note string
	outer     *part
	printed   bool
}

type parts struct{ now, outer *part }

// heading begins a part, note one within it, and resume goes back to the outer one.
func (p *parts) heading(text string) {
	p.outer = nil
	p.note(text)
	p.outer = p.now
}

func (p *parts) note(text string) {
	if p.outer != nil {
		text = p.outer.tag + ", " + text
	}
	tag, _, _ := strings.Cut(text, ": ")
	p.now = &part{tag: tag, note: text, outer: p.outer}
}

func (p *parts) resume() { p.now = p.outer }

// tagged puts the tag before a remark, and first prints the notes that are due. A nil part has none.
func (p *part) tagged(f *file, remark string) string {
	if p == nil {
		return remark
	}
	p.outer.tagged(f, "")
	if !p.printed && p.note != p.tag {
		f.note("%s", p.note)
	}
	p.printed = true
	return strings.TrimSuffix(p.tag+": "+remark, ": ")
}

// listed names registers or numbers.
func listed[T any](x []T) string { return strings.Trim(fmt.Sprint(x), "[]") }

// begin opens a unit, which is called as Lname. The lines of doc say what it computes, in which registers, and which C
// it follows. They are printed above it, with the file that wrote it.
func (f *file) begin(name string, doc ...string) {
	f.unit, f.names = name, map[string]string{}
	f.line("%s\n", f.unwind)
	_, source, _, _ := runtime.Caller(1)
	f.line("/* %s (gen/%s)%s */", name, path.Base(source), strings.Join(append([]string{""}, doc...), "\n * "))
	f.line("\tgap 16\n\t.p2align 4\nL%s:", name) // gap is in asm/elf.inc
}

// source is the text of a file of C, without comments.
func source(name string) []byte {
	text, err := os.ReadFile(name)
	if err != nil {
		log.Fatal(err)
	}
	return regexp.MustCompile(`(?s)/\*.*?\*/`).ReplaceAll(text, nil)
}

// enums evaluates the enumerations in text, and lists the names of the first. Expressions are read as Go, which binds
// shifts, &, | and ^ tighter than C does.
func enums(text []byte) (value map[string]int, first []string) {
	value, scope := map[string]int{}, types.NewPackage("c", "c")
	for i, list := range regexp.MustCompile(`(?s)enum[^{]*\{(.*?)\}`).FindAllSubmatch(text, -1) {
		next := "0"
		for _, item := range strings.Split(string(list[1]), ",") {
			name, expression, given := strings.Cut(item, "=")
			if name = strings.TrimSpace(name); given {
				next = expression
			}
			x, err := types.Eval(token.NewFileSet(), scope, token.NoPos, next)
			if err != nil {
				log.Fatal(err)
			}
			scope.Scope().Insert(types.NewConst(token.NoPos, scope, name, x.Type, x.Value))
			n, _ := numbers.Int64Val(x.Value)
			value[name], next = int(n), name+" + 1"
			if i == 0 {
				first = append(first, name)
			}
		}
	}
	return value, first
}

// The codes and the layout of the memory, in bytes, come from c/machine.h, that of a modulus from c/modulus.c, and the
// bits of cpu from c/fastp.h.
var header, codes = counted(enums(slices.Concat(source("c/machine.h"), source("c/modulus.c"), source("c/fastp.h"))))

// counted stops the generator unless the codes count up from END and CHECK, as the trees of comparisons take them to.
func counted(value map[string]int, codes []string) (map[string]int, []string) {
	for i, name := range codes {
		require(value[name] == i, "the code of "+name)
	}
	require(codes[0] == "END" && codes[1] == "CHECK", "the first codes")
	return value, codes
}

// passes is the count that fastp_init in c/curve.c gives INVERT for a modulus of so many bits.
var passes = func(bits int) int {
	m := regexp.MustCompile(`int steps = (.*?);\s*c->passes = (.*?);`).FindSubmatch(source("c/curve.c"))
	value, _ := enums(fmt.Appendf(nil, "enum { bits = %d, steps = %s, passes = %s }", bits, m[1], m[2]))
	return value["passes"]
}

// layout is the value of a name in the headers, and code that of an instruction.
func layout(name string) int {
	value, ok := header[name]
	if !ok {
		panic("the headers have no " + name)
	}
	return value
}
func code(name string) int {
	if !slices.Contains(codes, name) {
		panic("no instruction " + name)
	}
	return layout(name)
}

var slot, digitsAt, scratchAt, fieldAt = 8 * layout("SLOT"), 8 * layout("DIGITS_AT"), 8 * layout("SCRATCH_AT"), 8 * layout("FIELD_AT")
var work, stride = slot * layout("WORK"), layout("CAPACITY") // stride is in words

const mask58 = 1<<58 - 1

// files has the writers by architecture.
var files = map[string]func(*file){}

// returnRoom is the number of bytes around a return that tools/shift.py shares out.
const returnRoom = 32

func main() {
	dir := "asm"
	if len(os.Args) > 1 {
		dir = os.Args[1]
	}
	c, rust := chains()
	to := map[bool][2]string{false: {dir, dir}, true: {"c", "rust/src"}}[dir == "asm"]
	for name, text := range map[string]string{to[0] + "/chains.h": c, to[1] + "/chains.rs": rust} {
		if err := os.WriteFile(name, []byte(text), 0o644); err != nil {
			log.Fatal(err)
		}
	}
	for arch, write := range files {
		if only := os.Getenv("ARCH"); only != "" && only != arch {
			continue
		}
		f := new(file)
		f.line("/* Code generated by go run ./gen. DO NOT EDIT. */\n#include \"abi.h\"")
		f.line("#if defined(FASTP_ASM) && defined(__%s__)\n\t.text", arch)
		write(f)
		f.line("\t.text\n#endif")
		parts := strings.Split(f.String(), "\tret\n")
		for i, n := range returns {
			if arch == "x86_64" && n >= 0 && i+1 < len(parts) {
				parts[i] += strings.Repeat("\tnop\n", n)
				parts[i+1] = fmt.Sprintf("\t.skip %d, 0xcc\n\tint3\n", returnRoom-n-1) + parts[i+1] // GNU as pads otherwise behind data
			}
		}
		if err := os.WriteFile(path.Join(dir, "machine_"+arch+".S"), []byte(strings.Join(parts, "\tret\n")), 0o644); err != nil {
			log.Fatal(err)
		}
	}
}
