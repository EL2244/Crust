package main

import (
	"reflect"
	"slices"
)

// Fields with four lanes read the lines of formula.go in two ways. In elements a name is one element, and a line has up
// to four values side by side, each with at most one product; _ leaves a lane out. In quads a name is four elements,
// and each lane does the same. Products come out carried, and sums take no instruction until they are factors or stored.
// The word in front goes to the field: "held" stores a sum as it is; the lines method of a field has the others.
type fourLanes[S summable[S]] struct {
	mul   func(a, b sideBySide[S], square bool, word string) sideBySide[S]
	store func(a sideBySide[S], carried bool, word string) sideBySide[S]
}

type summable[S any] interface {
	by(c int) S
	and(more ...S) S
}

// What is no straight formula is written in Go, on a sum for each lane.
type sideBySide[S summable[S]] [4]S

func (x sideBySide[S]) and(y sideBySide[S]) sideBySide[S] {
	return sideBySide[S]{x[0].and(y[0]), x[1].and(y[1]), x[2].and(y[2]), x[3].and(y[3])}
}
func (x sideBySide[S]) by(c int) sideBySide[S] {
	return sideBySide[S]{x[0].by(c), x[1].by(c), x[2].by(c), x[3].by(c)}
}
func (x sideBySide[S]) less(y sideBySide[S]) sideBySide[S] { return x.and(y.by(-1)) }
func (x sideBySide[S]) from(a, b, c, d int) sideBySide[S] {
	return sideBySide[S]{x[a], x[b], x[c], x[d]}
}

func sumIn[S summable[S]](c []int, x []S) S {
	sum := x[0].by(c[0])
	for i := range x[1:] {
		sum = sum.and(x[1+i].by(c[1+i]))
	}
	return sum
}

func valueIn[T any](v map[string]T) func(call, name string) T {
	return func(call, name string) T {
		x, found := v[name]
		require(found && call == "", "no value: "+call+" "+name)
		return x
	}
}

// ends does what the sign asks for, unless the values are bare products, which mul has stored.
func (w fourLanes[S]) ends(l formulaLine, x sideBySide[S], bare bool) sideBySide[S] {
	require(l.sign != ":=" && (!bare || l.sign == "="), "no product waits in lanes: "+l.text)
	if bare || l.sign == "~" && l.hints == nil {
		return x
	}
	return w.store(x, l.sign == "=", l.word())
}

// word is the one word in front, if there is one.
func (l formulaLine) word() string {
	require(len(l.hints) < 2, "two words in front of "+l.text)
	return append(l.hints, "")[0]
}

func isProduct(t monomial) bool { return t.a != nil }
func isBare(sum []monomial) bool {
	return len(sum) == 1 && sum[0].c == 1 && isProduct(sum[0]) && !slices.ContainsFunc(slices.Concat(sum[0].a, sum[0].b), isProduct)
}

func (w fourLanes[S]) elements(text string, v map[string]S) {
	for _, l := range formulas(text) {
		var a, b, p, x sideBySide[S]
		require(len(l.names) <= 4, "five lanes: "+l.text)
		sums := algebra[S]{valueIn(v), func(S, S) S { panic("three factors: " + l.text) }, sumIn[S]}
		bare, square, some := true, true, false
		for i, name := range l.names {
			if name == "_" {
				require(reflect.DeepEqual(l.terms(i), []monomial{{c: 1, name: "_"}}), "a value without a name: "+l.text)
				continue
			}
			products := slices.DeleteFunc(l.terms(i), func(t monomial) bool { return !isProduct(t) })
			require(len(products) < 2, "two products in a lane: "+l.text)
			for _, t := range products {
				a[i], b[i], some, square = sums.of(t.a), sums.of(t.b), true, square && reflect.DeepEqual(t.a, t.b)
			}
			bare = bare && isBare(l.terms(i))
		}
		if word := ""; some {
			if bare {
				word = l.word()
			}
			p = w.mul(a, b, square, word)
		}
		for i, name := range l.names {
			if name != "_" {
				x[i] = algebra[S]{valueIn(v), func(S, S) S { return p[i] }, sumIn[S]}.of(l.terms(i))
			}
		}
		x = w.ends(l, x, bare)
		for i, name := range l.names {
			v[name] = x[i]
		}
		delete(v, "_")
	}
}

func (w fourLanes[S]) quads(text string, v map[string]sideBySide[S]) {
	for _, l := range formulas(text) {
		require(len(l.names) == 1, "a name has all lanes: "+l.text)
		bare, word := isBare(l.terms(0)), ""
		if bare {
			word = l.word()
		}
		v[l.names[0]] = w.ends(l, algebra[sideBySide[S]]{valueIn(v),
			func(a, b sideBySide[S]) sideBySide[S] { return w.mul(a, b, reflect.DeepEqual(a, b), word) },
			func(c []int, x []sideBySide[S]) sideBySide[S] {
				sum := x[0].by(c[0])
				for i := range x[1:] {
					sum = sum.and(x[1+i].by(c[1+i]))
				}
				return sum
			}}.of(l.terms(0)), bare)
	}
}
