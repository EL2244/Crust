package main

import (
	"fmt"
	"slices"
)

// The leaves that called384 calls. Each has one line, so it may write over what it reads. All values are tight.
var small384 = [][]string{{"mul", "r = a*b", "r", "a", "b"}, {"square", "r = a*a", "r", "a"}, {"plus", "r = a + b", "r", "a", "b"},
	{"sub", "r = a - b", "r", "a", "b"}, {"minus", "r = -a", "r", "a"}, {"half", "r = half(a)", "r", "a"},
	{"unh", "r = unh(v)", "r", "v"}, {"raise", "v = raise(n)", "v", "n"}}

// The addresses that a piece is given wait in the last spare place.
const givenAt384 = spareEnd384 - 48

// A call384 is a leaf, its result and its operands.
type call384 []string

// called384 writes lines as calls of those leaves, in order, and reduces every value. Names without a home take the places from spare on.
func called384(f *file, piece, text string, home map[string]site, args int, spare []int) {
	var calls []call384
	now, count := map[string]string{}, 0
	emit := func(leaf string, in ...string) string {
		count++
		calls = append(calls, append(call384{leaf, fmt.Sprint("·", count)}, in...))
		return calls[len(calls)-1][1]
	}
	named := func(name string) string {
		_, ok := home[name]
		require(ok || now[name] != "", "no value "+name)
		return map[bool]string{true: name, false: now[name]}[ok]
	}
	var sum func(terms []monomial) string
	sum = func(terms []monomial) (r string) {
		terms = slices.Clone(terms)
		slices.SortStableFunc(terms, func(x, y monomial) int { return oneIf(x.c < 0) - oneIf(y.c < 0) })
		for _, x := range terms {
			require(x.c != 0, "a term times 0")
			y := ""
			if x.a == nil {
				require(x.name != "v", "v is not tight")
				require(x.call == "", "a call stands alone")
				y = named(x.name)
			} else if slices.Equal(namesOf(x.a), namesOf(x.b)) {
				y = emit("square", sum(x.a))
			} else {
				y = emit("mul", sum(x.a), sum(x.b))
			}
			for range max(x.c, -x.c) {
				if r != "" {
					r = emit([]string{"plus", "sub"}[oneIf(x.c < 0)], r, y)
				} else if r = y; x.c < 0 {
					r = emit("minus", y)
				}
			}
		}
		return r
	}
	for _, line := range formulas(text) {
		line.knows("|")
		require(len(line.names) == 1, "cannot write "+line.text)
		name, terms, before := line.names[0], line.terms(0), len(calls)
		require(line.sign != ":=" || len(terms) == 1 && terms[0].a != nil, "cannot write "+line.text)
		if x := terms[0]; len(terms) == 1 && x.c == 1 && x.call != "" {
			require(slices.Contains([]string{"half", "unh", "raise"}, x.call), "no such call: "+x.call)
			emit(x.call, named(x.name))
		} else if r := sum(terms); len(calls) == before {
			emit("copy", r)
		}
		if _, ok := home[name]; ok {
			calls[len(calls)-1][1] = name
		} else {
			now[name] = calls[len(calls)-1][1]
		}
	}
	require(args <= 6 && !slices.ContainsFunc(spare, func(at int) bool { return at < spareEnd384 && at+48 > givenAt384 }), "no room for the addresses")
	f.line("Ltimes384_%s:", piece)
	for i := range args {
		f.op("str x%d, [sp, #%d]", i, givenAt384+8*i)
	}
	at := map[string]int{}
	for n, c := range calls {
		for _, x := range c[2:] {
			if place, ok := at[x]; ok && !slices.Contains(spare, place) &&
				!slices.ContainsFunc(calls[n+1:], func(d call384) bool { return slices.Contains(d[2:], x) }) {
				spare = append([]int{place}, spare...)
			}
		}
		if _, ok := home[c[1]]; !ok {
			require(len(spare) > 0, "no place for a value of "+piece)
			at[c[1]], spare = spare[0], spare[1:]
		}
		for i, x := range c[1:] {
			r, s := fmt.Sprint("x", i), home[x]
			if place, ok := at[x]; ok {
				s = site{"sp", place}
			}
			if s.base == "sp" {
				point(f, r, s.at)
				continue
			} else if s.base == "" {
				f.op("ldr %s, [sp, #%d]", r, rowAt384)
			} else {
				f.op("ldr %s, [sp, #%d]", r, givenAt384+8*int(s.base[1]-'0'))
			}
			if s.at != 0 {
				f.op("add %s, %[1]s, #%d", r, s.at)
			}
		}
		if c[0] == "copy" {
			f.ops("ldp q0, q1, [x1]", "ldr q2, [x1, #32]", "stp q0, q1, [x0]", "str q2, [x0, #32]")
		} else {
			f.op("bl Ltimes384_%s", c[0])
		}
	}
	for i := range args {
		f.op("ldr x%d, [sp, #%d]", i, givenAt384+8*i)
	}
	f.line("Ltimes384_%s_end:", piece)
}
