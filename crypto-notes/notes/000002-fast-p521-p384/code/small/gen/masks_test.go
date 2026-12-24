package main

import (
	"os"
	"regexp"
	"strings"
	"testing"
)

// staleMasks counts the masks that are loaded from memory, and those whose way through AX hides a value that is read later.
func staleMasks(text string) (n int) {
	ax, written := regexp.MustCompile(`%[er]?ax\b|%al\b`), regexp.MustCompile(`^\s(lea|mov|kmov|vmov)\w* [^,]*(\([^)]*\))?, %[er]ax\s*$|xorl %eax, %eax`)
	lines := strings.Split(regexp.MustCompile(`(?m)\s*/\* .*\*/$`).ReplaceAllString(text, ""), "\n")
	for i, l := range lines {
		if !strings.HasPrefix(l, "\tkmov") || !strings.Contains(l, ", %k") {
			continue
		}
		if strings.Contains(l, "(") {
			n++
		} else if ax.MatchString(l) && strings.Contains(lines[i-1], " $0x") {
			for _, next := range lines[i+1:] {
				if reads := ax.MatchString(next); reads || next == "\tret" { // callers set AX before each call that reads it
					n += oneIf(reads && (!written.MatchString(next) || strings.Contains(next, "(%rax")))
					break
				}
			}
		}
	}
	return
}

func TestMasks(t *testing.T) {
	text, _ := os.ReadFile("asm/machine_x86_64.S")
	if n := staleMasks(string(text)); n != 0 {
		t.Error(n, " masks break the rule")
	}
	for _, control := range []string{"\tkmovw 8(%rsi), %k1", "\tmovl $0x3, %eax\n\tkmovw %eax, %k1\n\tvmovdqu (%rax), %ymm0"} {
		if staleMasks(control) != 1 {
			t.Error("not seen: ", control)
		}
	}
}
