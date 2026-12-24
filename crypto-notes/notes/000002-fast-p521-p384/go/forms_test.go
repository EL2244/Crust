package fastp

import (
	"encoding/binary"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// The words that stand for instructions in the assembly for arm64 are those that LLVM's assembler makes of the text beside them.
func TestForms(t *testing.T) {
	if _, err := exec.LookPath("llvm-mc"); err != nil {
		lacks(t, "assembler", err)
	}
	form := regexp.MustCompile(`(?m)^#define \w+\((.*?)\) WORD \$(.*?) +// (.*)$`)
	r := seeded(t)
	files, _ := filepath.Glob("*_arm64.s")
	if len(files) < 3 {
		lacks(t, "assembler", "too few files")
	}
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			lacks(t, "assembler", err)
		}
		forms := form.FindAllStringSubmatch(string(text), -1)
		if len(forms) != strings.Count(string(text), " WORD ") {
			t.Fatal(file, " has words without their text")
		}
		for _, f := range forms {
			for range 20 {
				word, want := f[2], f[3]
				for _, name := range strings.Split(f[1], ", ") {
					n := fmt.Sprint(map[string]int{"shift": 1 + r.IntN(3), "i": r.IntN(4), "p": r.IntN(16)}[name])
					if len(name) == 1 && strings.Contains("mnd", name) {
						n = fmt.Sprint(r.IntN(32))
					} else if name == "shift" && !strings.HasPrefix(want, "adr") {
						n = fmt.Sprint(1 + r.IntN(32<<strings.Count(want, "vd.2d")))
					}
					word = regexp.MustCompile(`\b`+name+`\b`).ReplaceAllString(word, n)
					want = regexp.MustCompile(`(\b[vzp]|[#[])`+name+`\b`).ReplaceAllString(want, "${1}"+n)
				}
				value, err := types.Eval(token.NewFileSet(), nil, token.NoPos, word)
				if err != nil {
					t.Fatal(err)
				}
				x, _ := constant.Uint64Val(value.Value)
				b := binary.LittleEndian.AppendUint32(nil, uint32(x))
				assembler := exec.Command("llvm-mc", "-triple=aarch64", "-mattr=+sve2", "-show-encoding")
				assembler.Stdin = strings.NewReader(want + "\n")
				if out, _ := assembler.CombinedOutput(); !strings.Contains(string(out), fmt.Sprintf("[%#02x,%#02x,%#02x,%#02x]", b[0], b[1], b[2], b[3])) {
					t.Fatalf("%s is not %#x: %s", want, x, out)
				}
			}
		}
	}
}
