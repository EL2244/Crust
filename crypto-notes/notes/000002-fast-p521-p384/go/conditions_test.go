//go:build conditions

package fastp

import (
	"fmt"
	"os"
	"runtime"
	"slices"
	"strings"
	"testing"
)

func init() { counted = true }

// The copies that testdata/conditions writes call these five functions.

func sawCondition[B ~bool](seen *[2]bool, b B) B {
	i := 0
	if b {
		i = 1
	}
	if !seen[i] {
		seen[i] = true
	}
	return b
}

func sawBit[W comparable](seen *[2]bool, w W) W {
	var zero W
	sawCondition(seen, w != zero)
	return w
}

func sawBlock(seen *[2]bool) {
	if !seen[1] {
		*seen = [2]bool{true, true}
	}
}

var unseen []func() []string

func sawFile(seen [][2]bool, names []string) {
	unseen = append(unseen, func() (lines []string) {
		for i, s := range seen {
			if s != [2]bool{true, true} {
				lines = append(lines, map[[2]bool]string{{}: "never run", {true}: "never true", {1: true}: "never false"}[s]+": "+names[i])
			}
		}
		return lines
	})
}

// sawJumps is sawFile for assembly, which notes the ways that are left.
func sawJumps(left [][2]bool, names []string) {
	seen := make([][2]bool, len(left))
	unseen = append(unseen, func() []string {
		for i, l := range left {
			seen[i] = [2]bool{!l[0], !l[1]}
		}
		return nil
	})
	sawFile(seen, names)
}

// After the tests every condition has been true and false and every block has run, but for the lines of
// testdata/conditions/unseen.txt. A branch that only a few inputs take, such as a back door, needs a test or a line there.
func TestMain(m *testing.M) {
	code := m.Run()
	if os.Getenv("FASTP_CHILD") != "" { // see child
		os.Exit(code)
	}
	var got, want, either []string
	for _, f := range unseen {
		got = append(got, f()...)
	}
	lacking := func(form string) bool {
		return !slices.ContainsFunc(configs521, func(c config) bool { return c.name == form })
	}
	text, err := os.ReadFile("testdata/conditions/unseen.txt")
	for line := range strings.Lines(string(text)) {
		if on, line, _ := strings.Cut(strings.TrimSpace(line), " "); on == "all" || on == runtime.GOARCH {
			want = append(want, line)
		} else if on == "cpu" {
			either = append(either, line)
		} else if form, name, _ := strings.Cut(line, " "); on == "without" && lacking(form) {
			either = append(either, name)
		} else if file, form, _ := strings.Cut(line, " "); on == "only" && lacking(form) {
			got = slices.DeleteFunc(got, func(line string) bool { return strings.Contains(line, ": "+file+" ") })
		}
	}
	for _, line := range got {
		_, name, _ := strings.Cut(line, ": ")
		if i := slices.Index(want, line); i >= 0 {
			want = slices.Delete(want, i, i+1)
		} else if i = slices.Index(either, name); i >= 0 {
			either = slices.Delete(either, i, i+1)
		} else {
			code = 1
			fmt.Println("No test covers this:", line)
		}
	}
	for _, line := range want {
		code = 1
		fmt.Println("Tests cover this, or it is gone; take it out of unseen.txt:", line)
	}
	if err != nil || len(unseen) == 0 {
		code = 1
		fmt.Println("The files were not rewritten, or unseen.txt is missing:", err)
	}
	fmt.Println("Conditions were counted on", runtime.GOARCH, "with the portable form and the form in use,", Implementation())
	os.Exit(code)
}
