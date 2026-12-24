package main

import (
	"regexp"
	"strings"
	"testing"
)

// TestNarrow finds nothing wider than 128 bits in the units that the field ifma128 runs.
func TestNarrow(t *testing.T) {
	f := new(file)
	files["x86_64"](f)
	runs := regexp.MustCompile("^(fastp_run_|L)(ifma128|enter|common|table|check|store|load|wadd|reduce|wmul|digits|invert128|leavenarrow|leave512_out)")
	unit, seen := "", 0
	for _, line := range strings.Split(f.String(), "\n") {
		if line = strings.TrimPrefix(line, "\tfunction "); !strings.HasPrefix(line, "\t") && !strings.ContainsAny(line, "/*#") && line != "" {
			unit = line
		} else if code, _, _ := strings.Cut(line, "/*"); runs.MatchString(unit) {
			if seen++; strings.Contains(code, "%ymm") || strings.Contains(code, "%zmm") || strings.Contains(code, "vzeroall") {
				t.Errorf("%s %s", unit, line)
			}
			if to := regexp.MustCompile("^\t(call|j[a-z]+) (L\\w+)").FindStringSubmatch(code); to != nil && !runs.MatchString(to[2]) &&
				to[2] != "Lleave" && to[2] != "Linvert" { // END without clearing passes by the wide stores; INVERT does not reach common
				t.Errorf("%s goes to %s", unit, to[2])
			}
		}
	}
	if seen < 8000 {
		t.Error("only ", seen, " lines")
	}
}
