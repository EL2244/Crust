package main

import (
	"fmt"
	"strings"
	"testing"
)

// The generator stops at what it cannot write.
func TestUnwritable(t *testing.T) {
	names := [24]string{"a", "b"}
	for text, write := range map[string]func(){
		"named c":  func() { newSums(names).of("a+c") },
		"named 3b": func() { newSums(names).of("a+3b") },
		"named d":  func() { walk("a b", "a = b·d") },
		"ADR":      func() { (&stream{pair: true}).addShl(new(value), new(value), 4) },
		"nothing":  func() { walk("a b", "a = b") },
		"to spill": func() {
			s, x := &stream{}, []*value{}
			for range len(wordRegisters) + spills + 1 {
				x = append(x, s.emit("MOVD $1, R%[1]d", "", false))
			}
			s.store(x, x[0], 0)
			s.lines()
		},
		"clears one word": func() {
			defer func(was []round) { stepping = was }(stepping)
			stepping = append(stepping[:5:5], round{"Y z hh", "-y z ^b-X", "e EE ^b-X", "0 2w 0"})
			p384.steps()
		},
	} {
		func() {
			defer func() {
				if r := fmt.Sprint(recover()); !strings.Contains(r, text) {
					t.Error(text, ": ", r)
				}
			}()
			write()
		}()
	}
}
