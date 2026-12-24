package main

import (
	"maps"
	"os"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// lostFrames follows the x86-64 text line by line and returns the first line before which the unwind data do not lead to
// the caller's frame, or "". behind has, for registers and for words of the stack, how far behind the address in
// them that frame begins. Signals from a timer (tests/unwind_test.c) seldom meet the ends of a unit.
func lostFrames(text string) string {
	number := func(s string) int { n, _ := strconv.ParseInt(strings.Trim(s, "$,"), 0, 64); return int(n) }
	narrow := regexp.MustCompile(`^%(?:e(..)|(r\d+)[dwb])$`)
	jumped := regexp.MustCompile(`^L\w*(aside|leave\w*):`) // units that a machine jumps to, in its frame
	var behind map[string]int
	base, offset, first := "", 0, false
	for _, l := range strings.Split(regexp.MustCompile(`(?s)/\*.*?\*/`).ReplaceAllString(text, ""), "\n") {
		w := strings.Fields(strings.ReplaceAll(l, ", ", " "))
		if first && jumped.MatchString(l) {
			behind["%rsp"] = frame + 8
		}
		if len(w) == 0 || !strings.HasPrefix(l, "\t") || w[0] == "gap" {
			continue
		}
		last := w[len(w)-1]
		switch w[0] {
		case ".cfi_startproc":
			behind, base, offset, first = map[string]int{"%rsp": 8}, "%rsp", 8, true
		case ".cfi_endproc":
			behind = nil
		case ".cfi_def_cfa_offset":
			offset = number(last)
		case ".cfi_def_cfa_register":
			base = last
		case ".cfi_def_cfa":
			base, offset = w[1], number(last)
		case ".cfi_escape": // the word at so many bytes from SP, plus the last number
			at := 0
			for i, b := range w[4 : len(w)-3] {
				at |= number(b) & 127 << (7 * i)
			}
			base, offset = strconv.Itoa(at)+"(%rsp)", number(last)
		}
		if w[0][0] == '.' || behind == nil {
			continue
		}
		first = false
		if d, known := behind[base]; !known || d != offset || w[0] == "ret" && behind["%rsp"] != 8 {
			return l
		}
		if m := narrow.FindStringSubmatch(last); m != nil {
			last = "%" + strings.Repeat("r", oneIf(m[1] != "")) + m[1] + m[2]
		}
		if last == "%rsp" {
			maps.DeleteFunc(behind, func(place string, _ int) bool { return place[0] != '%' })
		}
		d, known := behind[last]
		switch {
		case w[0] == "pushq":
			behind["%rsp"] += 8
		case strings.HasPrefix(w[0], "cmp") || strings.HasPrefix(w[0], "test"):
		case known && w[0] == "subq" && w[1][0] == '$':
			behind[last] = d + number(w[1])
		case known && w[0] == "addq" && w[1][0] == '$':
			behind[last] = d - number(w[1])
		case known && w[0] == "leaq" && strings.HasSuffix(w[1], "("+last+")"):
			behind[last] = d - number(w[1][:strings.Index(w[1], "(")])
		default:
			from, has := behind[w[min(1, len(w)-1)]]
			if delete(behind, last); has && (w[0] == "movq" || w[0] == "vmovq") {
				behind[last] = from
			}
		}
	}
	return ""
}

func TestUnwindData(t *testing.T) {
	text, _ := os.ReadFile("asm/machine_x86_64.S")
	if l := lostFrames(string(text)); l != "" {
		t.Error("the caller is lost before ", l)
	}
	const begin = "\t.cfi_startproc\n\tpushq %rbx\n"
	for _, control := range []string{"\tnop", "\t.cfi_def_cfa_offset 24\n\tnop", "\t.cfi_def_cfa_offset 16\n\tret",
		"\t.cfi_def_cfa_offset 16\n\tmovq %rsp, %r13\n\t.cfi_def_cfa_register %r13\n\txorl %r13d, %r13d\n\tnop"} {
		if lostFrames(begin+control) == "" {
			t.Error("not seen: ", control)
		}
	}
}
