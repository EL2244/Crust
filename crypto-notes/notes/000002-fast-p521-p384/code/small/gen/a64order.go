package main

import (
	"fmt"
	"os"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

var (
	anyRegister = regexp.MustCompile(`\b[xqv]\d+`)
	atOffset    = regexp.MustCompile(`\[(x\d+), #(\d+)\]`)
)

// timedA64 writes straight code for AArch64 in the order that gen/orders.txt has for it, as timed does for x86. An
// instruction stays behind the writers of what it reads, and behind the readers and writers of what it writes: registers,
// the flags, and words of memory. Different bases are taken not to overlap: a leaf's places are apart, or else the spare
// one, whose words reach no result.
func timedA64(f *file, name string, write func(*file)) {
	g := &file{print: f.print, names: f.names}
	write(g)
	lines := slices.DeleteFunc(strings.Split(strings.TrimSuffix(g.String(), "\n"), "\n"), func(s string) bool { return s[1] == '/' })
	needs, writer, readers := make([][]int, len(lines)), map[string]int{}, map[string][]int{}
	for n, line := range lines {
		text, _, _ := strings.Cut(line, "/*")
		op, regs := strings.Fields(text)[0], anyRegister.FindAllString(strings.ReplaceAll(text, "q", "v"), -1)
		results := 1 + oneIf(op == "ldp")
		if op[:2] == "st" {
			results = 0
		}
		writes, reads := slices.Clone(regs[:results]), slices.Clone(regs[results*oneIf(op != "usra"):])
		if m := atOffset.FindStringSubmatch(text); m != nil {
			at, _ := strconv.Atoi(m[2])
			for k := range (1 + oneIf(op[2] == 'p')) * (1 + oneIf(regs[0][0] == 'v')) {
				if word := fmt.Sprint(m[1], " ", at+8*k); results == 0 {
					writes = append(writes, word)
				} else {
					reads = append(reads, word)
				}
			}
		} else if op == "adds" {
			writes = append(writes, "flags")
		} else if op == "adc" {
			reads = append(reads, "flags")
		} else {
			require(slices.Contains(strings.Fields("add addp and ext mul shl smulh sub umulh ushl usra zip1 zip2"), op), "timedA64 does not know "+op)
		}
		for _, x := range slices.Concat(reads, writes) {
			if w, ok := writer[x]; ok {
				needs[n] = append(needs[n], w)
			}
		}
		for _, x := range reads {
			readers[x] = append(readers[x], n)
		}
		for _, x := range writes {
			needs[n] = append(needs[n], slices.DeleteFunc(readers[x], func(k int) bool { return k == n })...)
			writer[x], readers[x] = n, nil
		}
	}
	order := orders[name]
	if dir := os.Getenv("PIECES"); dir != "" {
		f.line("\t.globl %s\n%[1]s:", name)
		require(os.WriteFile(dir+"/"+name, []byte(fmt.Sprint(len(lines), needs)), 0o644) == nil, "cannot write to "+dir)
	}
	if os.Getenv("PIECES")+os.Getenv("PLAIN") != "" {
		order = steps(0, 1, len(lines))
	}
	require(len(order) == len(lines), "the order of "+name+" is missing or for other code")
	done := make([]bool, len(lines))
	for _, n := range order {
		require(!done[n] && !slices.ContainsFunc(needs[n], func(k int) bool { return !done[k] }), "the order of "+name+" is wrong")
		done[n] = true
		f.line("%s", lines[n])
	}
}
