package fastp

import (
	"os"
	"slices"
	"strings"
	"testing"

	"golang.org/x/sys/cpu"
)

// FASTP_WANT lists, with commas, what a machine for tests is meant to have, so that tests fail without it and do not skip:
// an implementation (ifma, avx2, sve2, neon, go; words for P-384), level (built for amd64.v3 or arm64.v8.2), frame (TestRegisters can read the frame
// of a signal), dit, generator (the go command and _asm), assembler (llvm-mc), ptrace (TestTraces).
var wanted = strings.FieldsFunc(os.Getenv("FASTP_WANT"), func(r rune) bool { return r == ',' })

var level bool

func lacks(t *testing.T, what string, why any) {
	t.Helper()
	if slices.Contains(wanted, what) || slices.Contains(required, what) {
		t.Fatal("FASTP_WANT or FASTP_REQUIRE has ", what, ": ", why)
	}
	t.Skip(why)
}

// FASTP_REQUIRE lists, as for C and Rust, the implementations that the tests have to run, selected or not, and dit.
var required = strings.FieldsFunc(os.Getenv("FASTP_REQUIRE"), func(r rune) bool { return r == ',' })

func TestRequired(t *testing.T) {
	for _, what := range required {
		run := !standard && slices.ContainsFunc(subjects(), func(c subject) bool { return c.name[6:] == what })
		if !run && (what != "dit" || !cpu.ARM64.HasDIT) {
			t.Error("not run: ", what)
		}
	}
}

func TestWanted(t *testing.T) {
	for _, what := range wanted {
		switch what {
		case "ifma", "avx2", "sve2", "neon", "go":
			if what != Implementation() {
				t.Error("the implementation is ", Implementation())
			}
		case "words":
			if what != configs384[len(configs384)-1].name {
				t.Error("P-384 has ", configs384[len(configs384)-1].name)
			}
		case "level":
			if !level {
				t.Error("not built for amd64.v3 or arm64.v8.2")
			}
		case "frame", "dit", "generator", "assembler", "ptrace":
		default:
			t.Error("unknown in FASTP_WANT: ", what)
		}
	}
}

// counted is set in the mode conditions, which adds code at each jump.
var counted bool
