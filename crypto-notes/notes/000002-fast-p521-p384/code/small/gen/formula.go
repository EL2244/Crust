package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Straight formulas are written in one language. Lines end with a semicolon or a new line, and a name
// stands for its latest value.
//
//	x = e          x is e, reduced or carried
//	x ~ e          a sum that is neither
//	x := a*b       a product that waits for a later line or step, which adds it up
//	x, y = d, e    values side by side, in lanes
//
// An expression has +, -, *, whole numbers in front, brackets, and calls such as half(x), which the field defines.
// Three factors are written a*(b*c). Words in front of a line end with a colon, or are "|": they say when, where or by which unit a
// value is made, and do not change it. Each field says which it knows, and refuses what it cannot write. A remark runs
// from # to the end of the line. Trees, loops and cofactors are Go, with the words mul, sqr, by, and, less.
type formulaLine struct {
	text  string // without the words in front
	hints []string
	names []string
	sign  string
	sums  []ast.Expr
}

// A monomial is c times an element, a call on one, or the product of two sums.
type monomial struct {
	c          int
	call, name string
	a, b       []monomial
}

var remarks = regexp.MustCompile("#.*")

func formulas(text string) (lines []formulaLine) {
	for _, s := range strings.FieldsFunc(remarks.ReplaceAllString(text, ""), func(r rune) bool { return r == ';' || r == '\n' }) {
		words, l := strings.Fields(s), formulaLine{}
		for len(words) > 0 && (words[0] == "|" || strings.HasSuffix(words[0], ":")) {
			l.hints, words = append(l.hints, strings.TrimSuffix(words[0], ":")), words[1:]
		}
		if len(words)+len(l.hints) == 0 {
			continue
		}
		at := slices.IndexFunc(words, func(w string) bool { return w == "=" || w == "~" || w == ":=" })
		require(at > 0, "no formula: "+s)
		l.text, l.sign = strings.Join(words, " "), words[at]
		for _, sum := range strings.Split(strings.Join(words[at+1:], " "), ",") {
			e, err := parser.ParseExpr(sum)
			require(err == nil && !strings.ContainsAny(sum, "/."), "no formula: "+s)
			l.sums = append(l.sums, e)
		}
		for _, name := range strings.Split(strings.Join(words[:at], " "), ",") {
			l.names = append(l.names, strings.TrimSpace(name))
		}
		require(len(l.names) == len(l.sums) && !slices.ContainsFunc(l.names, func(s string) bool { return !token.IsIdentifier(s) }), "no formula: "+s)
		for i, name := range l.names {
			require(name == "_" || !slices.Contains(l.names[:i], name), "two values for "+name)
		}
		lines = append(lines, l)
	}
	return lines
}

// withNames replaces words by pairs, as of parameters and arguments.
func withNames(text string, pairs ...string) string {
	return regexp.MustCompile(`[\pL_][\pL\pN_]*`).ReplaceAllStringFunc(text, func(s string) string {
		for i := 0; i < len(pairs); i += 2 {
			if pairs[i] == s {
				return pairs[i+1]
			}
		}
		return s
	})
}

// withNumbers puts i for $ and j for @.
func withNumbers(text string, i, j int) string {
	return strings.NewReplacer("$", fmt.Sprint(i), "@", fmt.Sprint(j)).Replace(text)
}

func (l formulaLine) has(hint string) bool { return slices.Contains(l.hints, hint) }

// knows refuses other words in front.
func (l formulaLine) knows(hints ...string) {
	for _, h := range l.hints {
		require(slices.Contains(hints, h), "no such word: "+h)
	}
}

// terms gives value i as a sum.
func (l formulaLine) terms(i int) []monomial { return termsOf(l.sums[i], 1) }

// reads lists the names on the right, in their order.
func (l formulaLine) reads() (names []string) {
	var walk func([]monomial)
	walk = func(sum []monomial) {
		for _, t := range sum {
			if walk(t.a); t.a == nil {
				names = append(names, t.name)
			}
			walk(t.b)
		}
	}
	for i := range l.sums {
		walk(l.terms(i))
	}
	return names
}

// termsOf multiplies out signs and numbers. Those in front of a product go to the product, and those in brackets to the factor.
func termsOf(e ast.Expr, c int) []monomial {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return []monomial{{c: c, name: e.Name}}
	case *ast.CallExpr:
		f, isName := e.Fun.(*ast.Ident)
		require(isName && len(e.Args) == 1, "a call takes one name")
		x, isName := e.Args[0].(*ast.Ident)
		require(isName, "a call takes one name")
		return []monomial{{c: c, call: f.Name, name: x.Name}}
	case *ast.UnaryExpr:
		require(e.Op == token.SUB, "not a sign")
		return termsOf(e.X, -c)
	case *ast.BinaryExpr:
		if e.Op != token.MUL {
			require(e.Op == token.ADD || e.Op == token.SUB, "not a sum")
			return append(termsOf(e.X, c), termsOf(e.Y, c*(1-2*oneIf(e.Op == token.SUB)))...)
		}
		if n, ok := wholeNumber(e.X); ok {
			return termsOf(e.Y, c*n)
		}
		left := e.X
		if m, ok := left.(*ast.BinaryExpr); ok && m.Op == token.MUL {
			n, ok := wholeNumber(m.X)
			require(ok, "three factors")
			c, left = c*n, m.Y
		} else if m, ok := left.(*ast.UnaryExpr); ok && m.Op == token.SUB {
			c, left = -c, m.X
		}
		a := termsOf(left, 1)
		require(len(a) > 1 || a[0].a == nil, "three factors")
		return []monomial{{c: c, a: a, b: termsOf(e.Y, 1)}}
	}
	panic("not a sum")
}

func wholeNumber(e ast.Expr) (int, bool) {
	if minus, ok := e.(*ast.UnaryExpr); ok && minus.Op == token.SUB {
		n, ok := wholeNumber(minus.X)
		return -n, ok
	}
	number, ok := e.(*ast.BasicLit)
	if !ok {
		return 0, false
	}
	n, err := strconv.Atoi(number.Value)
	require(err == nil, "not a whole number")
	return n, true
}

// An algebra is what a field of values T does with sums. added is never given an empty list.
type algebra[T any] struct {
	value   func(call, name string) T
	product func(a, b T) T
	added   func(c []int, x []T) T
}

func (f algebra[T]) of(sum []monomial) T {
	c, x := make([]int, len(sum)), make([]T, len(sum))
	for i, t := range sum {
		if c[i] = t.c; t.a == nil {
			x[i] = f.value(t.call, t.name)
		} else {
			x[i] = f.product(f.of(t.a), f.of(t.b))
		}
	}
	return f.added(c, x)
}
