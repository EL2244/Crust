package fastp

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// An instruction is a statement of an assembly file, also in the body of a macro. Other statements have no name.
type instruction struct{ file, unit, arch, name, operands string }

// instructions reads all assembly of the package. Names are spelt as in testdata/instructions.txt.
func instructions(t *testing.T) (all []instruction) {
	files, _ := filepath.Glob("*.s")
	if len(files) < 6 {
		t.Fatal("too few assembly files found: ", files)
	}
	macros, opcode := regexp.MustCompile(`(?m)^#define (\w+)(\(.*?\))?`), regexp.MustCompile(`^[A-Z][A-Z0-9]*$`)
	word := regexp.MustCompile(`WORD \$.*// (\w+) ([vzp]?)(.*)`)
	sized := regexp.MustCompile(`^(AD[CD]|AD[CO]X|ANDN?|BT[RS]?|BZHI|CMP|DEC|IMUL|INC|LEA|MOV|MULX|NEG|NOT|X?OR|RORX|S[AH]RX?|SBB|SHLX?|SUB|TEST)3?[BWLQ]$`)
	conditional := map[string]*regexp.Regexp{"amd64": regexp.MustCompile(`^(CMOV|J).*`),
		"arm64": regexp.MustCompile(`^(B)(EQ|NE|[HL][SIO]|C[SC]|MI|PL|V[SC]|[GL][ET])$`)}
	for _, file := range files {
		text, _ := os.ReadFile(file)
		arch, other := file[len(file)-7:len(file)-2], map[string]bool{"TEXT": true, "DATA": true, "GLOBL": true}
		for _, m := range macros.FindAllSubmatch(text, -1) {
			other[string(m[1])] = true
		}
		unit := ""
		for line := range strings.Lines(macros.ReplaceAllString(string(text), "")) {
			if rest, found := strings.CutPrefix(line, "TEXT "); found {
				unit, _, _ = strings.Cut(rest, "(")
			}
			if w := word.FindStringSubmatch(line); w != nil {
				all = append(all, instruction{file, unit, arch, strings.ToUpper(strings.Trim(w[2], "p") + w[1]), w[2] + w[3]})
				continue
			}
			line, _, _ = strings.Cut(line, "//")
			for statement := range strings.SplitSeq(strings.TrimRight(line, "\\\n"), ";") {
				name, operands, _ := strings.Cut(strings.Join(strings.Fields(statement), " "), " ")
				name, _, _ = strings.Cut(name, ".")
				if !opcode.MatchString(name) || other[name] || operands == "" && name[0] == 'R' && name != "RET" {
					name, operands = "", statement // a label, a call of a macro, or the register that a macro names
				}
				if arch == "amd64" && (name == "SHLQ" || name == "SHRQ") && strings.Count(operands, ",") == 2 {
					name = name[:3] + "D"
				} else if arch == "amd64" {
					name = sized.ReplaceAllString(name, "$1")
				}
				if name == "FMOVD" && !strings.Contains(operands, "(") {
					name = "FMOV" // between registers
				}
				all = append(all, instruction{file, unit, arch, conditional[arch].ReplaceAllString(name, "$1"), operands})
			}
		}
	}
	return all
}

// The assembly has the instructions of the lists and no other, so that a new one is looked up, with the extension that
// it needs; and the documents name those whose time is assumed to be fixed.
// There is no floating point, and VPCMPGTQ compares a count with the numbers of the lanes.
func TestInstructions(t *testing.T) {
	lists, _ := os.ReadFile("testdata/instructions.txt")
	readme, _ := os.ReadFile("README.md")
	assembly, _ := os.ReadFile("ASSEMBLY.md")
	class, unused := map[string]string{"amd64": "none", "arm64": "none"}, map[string]bool{}
	for line := range strings.Lines(string(lists)) {
		if f := strings.Fields(line); len(f) > 2 && f[0] != "#" {
			for _, name := range f[2:] {
				class[f[0]+name], unused[f[0]+" "+name] = f[1], true
			}
		}
	}
	floating := regexp.MustCompile(`^V(ADD|SUB|MUL|DIV|SQRT|F|CVT|ROUND|MIN|MAX|CMP).*[PS][SD]`)
	for _, i := range instructions(t) {
		c := class[i.arch+i.name]
		delete(unused, i.arch+" "+i.name)
		if i.name == "FMOV" && !strings.HasSuffix(i.unit, "Words") {
			t.Errorf("%s: FMOVD %s; only the units on words keep counts and addresses so", i.unit, i.operands)
		}
		if floating.MatchString(i.name) || i.name == "VPCMPGTQ" && !strings.Contains(i.operands, "<>") {
			t.Errorf("%s: %s %s is for public numbers", i.file, i.name, i.operands)
		}
		if c == "assumed" {
			named := regexp.MustCompile(`(?i)\b` + strings.TrimPrefix(i.name, map[string]string{"arm64": "V"}[i.arch]) + `\b`)
			if !named.Match(readme) && !named.Match(assembly) {
				c = ""
			}
		}
		if class[i.arch+i.name] = "seen"; c == "" {
			t.Errorf("%s: %s %s is not listed, or not named in the documents", i.file, i.name, i.operands)
		}
	}
	for name := range unused {
		t.Error(name, " is listed and not used")
	}
}

// Jumps and calls name their targets, and the registers of the platform and of the goroutine are left alone. So are those
// by which a signal handler finds the callers: only the assembler moves the stack pointer, and on arm64 a function
// without a frame, which has its way back in R30, calls no other.
func TestTargets(t *testing.T) {
	target := regexp.MustCompile(`^([a-z]\w*|\w+<>\(SB\))$`)
	kept := map[string]*regexp.Regexp{"amd64": regexp.MustCompile(`\b(R14|TLS)|(^|, )SP$`),
		"arm64": regexp.MustCompile(`\b(R18|R28|R29|R30|RSP|LR|g\b)`)}
	frameless := false
	for _, i := range instructions(t) {
		if strings.HasPrefix(i.operands, "TEXT") {
			frameless = i.arch == "arm64" && strings.Contains(i.operands, "NOFRAME")
		}
		jump := i.name == "J" || i.name == "JMP" || i.name == "CALL" || i.name == "B"
		if jump && !target.MatchString(i.operands) || i.name == "RET" && i.operands != "" || kept[i.arch].MatchString(i.operands) ||
			frameless && i.name == "CALL" {
			t.Errorf("%s: %s %s", i.file, i.name, i.operands)
		}
	}
}

// On amd64 no conditional move reads memory, since one that is not taken may skip its load. General registers and flags
// get words from the frame alone (secrets.go).
func TestLoads(t *testing.T) {
	memory, other := regexp.MustCompile(`\((\w+)\)`), regexp.MustCompile(`^(V|KMOV|PREFETCH|LEA|CALL|J$)`)
	for _, i := range instructions(t) {
		m := memory.FindStringSubmatchIndex(i.operands)
		if i.arch != "amd64" || i.name == "" || m == nil || other.MatchString(i.name) {
			continue
		}
		base, last := i.operands[m[2]:m[3]], !strings.Contains(i.operands[m[1]:], ",")
		if i.name == "CMOV" || base != "SP" && base != "FP" && !(i.name == "MOV" && last) {
			t.Errorf("%s: %s %s", i.file, i.name, i.operands)
		}
	}
}
