package main

import (
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"
	"time"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// candidate is a function that runs a window, or a turn of the level, DI times, with the jobs of name in the order given.
func candidate(name string, order []int, k int) (text string, numbers []int, ok bool) {
	defer func() { ok = recover() == nil }()
	defer func(old []int) { orders[name] = old }(orders[name])
	orders[name] = order
	f := x86File()
	f.unit = fmt.Sprint("candidate", k)
	write := func(block string, p *lines, form int) {
		_, jobs := write521x(f, block, p, slotsAt521x, form)
		for _, j := range jobs {
			numbers = append(numbers, []int{j.number}[:oneIf(block == name)]...)
		}
	}
	f.line(".p2align 6\n.globl %s\n%[1]s: push %%rbx; push %%rbp; push %%r12; push %%r13; push %%r14; push %%r15", f.unit)
	f.line("mov %%rsp, %%r14; sub $32768, %%rsp; and $-32, %%rsp; mov %%r14, (%%rsp); mov %%rdi, 8(%%rsp)")
	constantsOpen(f)
	f.label("turn")
	if name == "times521level" {
		write(name, level521x(), called521x)
	} else {
		f.MOVQ(I32(5), at(2, RSP))
		f.label("double")
		write("times521double", state521x("nu T h Y Z", double521x), inline521x)
		f.line("decq 16(%%rsp); jne %s", f.to("double"))
		write("times521add", state521x("nu T h Y Z x y", add521x), inline521x)
	}
	f.line("decq 8(%%rsp); jne %s; mov (%%rsp), %%rsp; pop %%r15; pop %%r14; pop %%r13; pop %%r12; pop %%rbp; pop %%rbx; ret", f.to("turn"))
	return f.String(), numbers, true
}

// ticks times the candidates in turns, and takes the best third of the runs of each.
func ticks(dir, name string, list ...[]int) (r []float64) {
	f, c, names := x86File(), "#include <stdio.h>\n#include <stdlib.h>\n#include <x86intrin.h>\ntypedef unsigned long long u;\n", ""
	f.line(".macro gap n\n.endm")
	leaves521x = nil
	for k, order := range list {
		text, _, _ := candidate(name, order, k)
		f.line("%s", text)
		c, names = c+fmt.Sprintf("void candidate%d(long);\n", k), names+fmt.Sprintf("candidate%d,", k)
	}
	writeLeaves521x(f)
	for label, words := range map[string][]uint64{"Lconstants": constants, "Lwide": wideConstants} {
		f.line(".p2align 6\n%s: .quad %s", label, strings.ReplaceAll(listed(words), " ", ","))
	}
	c += "void (*f[])(long) = {" + names + "}; enum { N = sizeof f / 8, R = 60 };" +
		"static int less(const void *a, const void *b) { return *(u *)a < *(u *)b ? -1 : 1; }" +
		"int main() { static u t[N][R]; for (int r = 0; r < R; r++) for (int k = 0; k < N; k++)" +
		"{ f[k](1); u a = __rdtsc(); f[k](4); t[k][r] = __rdtsc() - a; }" +
		"for (int k = 0; k < N; k++) { qsort(t[k], R, 8, less); u s = 0; for (int i = 0; i < R / 3; i++) s += t[k][i]; printf(\"%f \", s / (R / 3 * 4.)); } }"
	os.WriteFile(dir+"/a.S", []byte(f.String()), 0o644)
	os.WriteFile(dir+"/main.c", []byte(c), 0o644)
	out, err := exec.Command("sh", "-c", "cd "+dir+" && cc -O1 -z noexecstack -o main main.c a.S && ./main").CombinedOutput()
	require(err == nil, string(out))
	for _, word := range strings.Fields(string(out)) {
		r = append(r, 0)
		fmt.Sscan(word, &r[len(r)-1])
	}
	return r
}

// SEARCH="times521double 300" gen_test -test.run SearchJobs looks for a faster order of jobs for 300 seconds, on the core
// that it runs on, and prints the line for gen/orders.txt.
func TestSearchJobs(t *testing.T) {
	name, seconds, dir := "", 0, t.TempDir()
	if fmt.Sscan(os.Getenv("SEARCH"), &name, &seconds); name == "" {
		t.Skip()
	}
	_, best, _ := candidate(name, orders[name], 0)
	for until := time.Now().Add(time.Duration(seconds) * time.Second); time.Now().Before(until); {
		list := [][]int{best}
		for len(list) < 12 {
			order := slices.Clone(best)
			for range 1 + rand.Intn(2) {
				i := rand.Intn(len(order))
				part := slices.Clone(order[i:min(len(order), i+1+rand.Intn(3)*rand.Intn(2))])
				order = slices.Delete(order, i, i+len(part))
				order = slices.Insert(order, min(max(0, i+rand.Intn(25)-12), len(order)), part...)
			}
			if _, _, ok := candidate(name, order, 0); ok && !slices.Equal(order, best) {
				list = append(list, order)
			}
		}
		r := ticks(dir, name, list...)
		if k := slices.Index(r, slices.Min(r)); r[k] < 0.998*r[0] {
			if again := ticks(dir, name, best, list[k], list[k], best); again[1]+again[2] < 0.999*(again[0]+again[3]) {
				best = list[k]
			}
		}
	}
	fmt.Println(ticks(dir, name, best), "\n"+name, listed(best))
}
