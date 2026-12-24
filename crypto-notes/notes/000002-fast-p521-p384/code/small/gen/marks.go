package main

import (
	"encoding/json"
	"fmt"
	"os"
)

// With MARKS=file, values at which a proof cuts the code are listed there, and the remarks say where each is made.
var marked = map[*planned]int{}

func mark(kind, name string, words []*planned) {
	path := os.Getenv("MARKS")
	if path == "" {
		return
	}
	ids, extents := []int{}, [][2]string{}
	for _, w := range words {
		if w != nil && marked[w] == 0 {
			marked[w] = len(marked) + 1
		}
		ids = append(ids, marked[w])
		if w != nil && w.lo != nil {
			extents = append(extents, [2]string{w.lo.String(), w.hi.String()})
		}
	}
	text, _ := json.Marshal(map[string]any{"kind": kind, "name": name, "ids": ids, "extents": extents})
	out, _ := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	fmt.Fprintln(out, string(text))
	out.Close()
}

func marksOf(s *instr, numbers []any) (text string) {
	for k, x := range s.out {
		if marked[x] != 0 {
			text += fmt.Sprintf(" #%d=%s%d", marked[x], map[bool]string{true: "v", false: "x"}[x.vector], numbers[k])
		}
	}
	return text
}
