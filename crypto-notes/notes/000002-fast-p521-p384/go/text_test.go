package fastp

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// The tests in this file read the source as text.

// No unit loads an argument straight into a general register (secrets.go), but the one that clears them.
func TestArgumentsByVectors(t *testing.T) {
	files, _ := filepath.Glob("*_amd64.s")
	for _, name := range files {
		text, _ := os.ReadFile(name)
		for _, line := range regexp.MustCompile(`.*\(FP\), .*`).FindAll(text, -1) {
			if !regexp.MustCompile(`, [XYZK]\d+$|level`).Match(line) {
				t.Errorf("%s: %s", name, line)
			}
		}
	}
	if len(files) < 3 {
		t.Error("files: ", files)
	}
}

// No load of eight bytes into a vector has an index, which steps from plane to plane, or reads digits (secrets.go).
// In the units of join none has a base that steps from column to column.
func TestSteppingLoads(t *testing.T) {
	const eight = `.*(VPBROADCASTQ|VMOVQ|VMOVDDUP|\.BCST).*`
	files, _ := filepath.Glob("*_amd64.s")
	units := 0
	for _, name := range files {
		text, _ := os.ReadFile(name)
		lines := regexp.MustCompile(eight+`\*\d\).*|.*VPMOVZXWQ.*\(.*`).FindAll(text, -1)
		for _, unit := range regexp.MustCompile(`(?s)TEXT ·step.*?RET`).FindAll(text, -1) {
			units++
			for _, step := range regexp.MustCompile(`(ADDQ|SUBQ) .*, (\w+)`).FindAllSubmatch(unit, -1) {
				lines = append(lines, regexp.MustCompile(eight+`\(`+string(step[2])+`\).*`).FindAll(unit, -1)...)
			}
		}
		for _, line := range lines {
			t.Errorf("%s: %s", name, line)
		}
	}
	if units != 4 {
		t.Error(units, " units")
	}
}

// useIFMA, useAVX2 and their like ask for every extension that their units use.
func TestExtensions(t *testing.T) {
	files, _ := filepath.Glob("*_amd64.s")
	for _, file := range slices.DeleteFunc(files, func(file string) bool { return file == "cpu_amd64.s" }) { // TestChoiceWithout
		file = strings.TrimSuffix(file, ".s")
		text, _ := os.ReadFile(file + ".s")
		source, _ := os.ReadFile(file + ".go")
		asked := regexp.MustCompile(`(?s)func use\w+\(\) {\s+if .*?{`).Find(source)
		if len(text) == 0 || len(asked) == 0 {
			t.Fatal(file, ".go is missing, or has no such function")
		}
		lines := regexp.MustCompile(`// Requires: (.*)`).FindAllSubmatch(text, -1)
		if len(lines) == 0 {
			t.Error(file, ": nothing read")
		}
		for _, line := range lines {
			for _, name := range strings.Split(string(line[1]), ", ") {
				switch name = strings.NewReplacer("BMI2", "BMI2", "BMI", "BMI1").Replace(name); name {
				case "SSE", "SSE2", "CMOV": // in all of amd64
				default:
					if !bytes.Contains(asked, []byte(".Has"+name+" ")) {
						t.Error(file, ": ", name)
					}
				}
			}
		}
	}
}

// multipliers names the units for amd64 that multiply in vector registers, themselves or by a subroutine.
func multipliers() (units []string) {
	files, _ := filepath.Glob("*_amd64.s")
	for _, file := range files {
		text, _ := os.ReadFile(file)
		products := "VPMADD|VPMUL"
		for range 4 { // the depth of calls
			for _, f := range strings.Split(string(text), "\nTEXT ")[1:] {
				if name, _, _ := strings.Cut(f, "("); regexp.MustCompile(`\t(` + products + `)`).MatchString(f) {
					products += `|\w+ +` + name
					if unit, ok := strings.CutPrefix(name, "·"); ok && !slices.Contains(units, unit) {
						units = append(units, unit)
					}
				}
			}
		}
	}
	return units
}

// A function in assembly that calls has a frame, so that the runtime can trace the stack at every instruction.
func TestFrames(t *testing.T) {
	files, _ := filepath.Glob("*.s")
	if len(files) < 6 {
		t.Error("too few assembly files found: ", files)
	}
	for _, file := range files {
		text, _ := os.ReadFile(file)
		for _, f := range strings.Split(string(text), "\nTEXT ")[1:] {
			if head, body, _ := strings.Cut(f, "\n"); strings.Contains(head, "NOFRAME") && strings.Contains(body, "\tCALL") {
				t.Error(file, ": ", head)
			}
		}
	}
}

// Only the units that begin with the test of the flag for SVE2 use it, and a flag of zero leads to NEON.
func TestFlagForSVE(t *testing.T) {
	text, _ := os.ReadFile("trios_arm64.s")
	units := 0
	for _, f := range strings.Split(string(text), "\nTEXT ")[1:] {
		if !regexp.MustCompile(`\t(PTRUE|Z[A-Z]+)\(`).MatchString(f) {
			continue
		}
		units++
		name, _, _ := strings.Cut(f, "<>")
		if !regexp.MustCompile(`^.*\n\tMOVD 1488\(R3\), R4 .*\n\tCBNZ R4, 2\(PC\)\n\tJMP ` + name + `neon<>`).MatchString(f) {
			t.Error(name)
		}
	}
	if units != 4 {
		t.Error(units, " units")
	}
}

// Four units can end in 40 stores of zero (TestDrainedUnits).
func TestDrainedText(t *testing.T) {
	text, _ := os.ReadFile("ifma_amd64.s")
	if n := len(regexp.MustCompile(`JPL +leave\n\tVPXORQ +X16, X16, X16\n(\tVMOVDQU64 +Y16, \(R8\)\n){40}\nleave:`).FindAll(text, -1)); n != 4 {
		t.Error(n, " units have them")
	}
}

// The inversions end by zeroing the word of their frame in which the rest of the counter waits.
func TestWaitingCleared(t *testing.T) {
	for file, unit := range map[string]string{"ifma_amd64.s": "divide", "avx2_amd64.s": "divide30"} {
		text, _ := os.ReadFile(file)
		body := regexp.MustCompile(`(?s)TEXT ·` + unit + `\(SB\).*?\tRET\n`).Find(text)
		if !regexp.MustCompile(`ADDQ +8\(SP\), AX(?s:.*)MOVQ +\$0x0+, 8\(SP\)\n\tVZEROUPPER\n\tRET\n$`).Match(body) {
			t.Error(unit)
		}
	}
}

// No profile may inline the functions that place frames.
func TestPlacesNotInlined(t *testing.T) {
	text, _ := os.ReadFile("frame_amd64.go")
	if n := strings.Count(string(text), "\nfunc "); n != 2 || strings.Count(string(text), "//go:noinline\nfunc ") != n {
		t.Error(n, " functions")
	}
}

// planes.clear keeps the form that was timed.
func TestClearInHalves(t *testing.T) {
	text, _ := os.ReadFile("planes.go")
	if !regexp.MustCompile(`n := f\.capacity.*\n\tfor .*\n.*\[:n/2\]\)\n.*\[n/2 : n\]\)\n\t}\n.*\[:spills/2\]\)\n.*\[spills/2 : spills\]\)\n`).Match(text) {
		t.Error("another form")
	}
}

// Only unnamed asks a field for its chains.
func TestAsking(t *testing.T) {
	files, _ := filepath.Glob("*.go")
	n := 0
	for _, name := range files {
		if text, _ := os.ReadFile(name); !strings.HasSuffix(name, "_test.go") {
			n += bytes.Count(text, []byte(".(chains)"))
		}
	}
	if n != 1 {
		t.Error(n, " places")
	}
}
