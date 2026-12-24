// Conditions writes copies of Go files in which each condition notes the values that it takes, and each block that no
// condition guards notes that it runs. In copies of assembly files, each conditional jump notes the way that it goes.
// conditions_test.go has the rest. From the package:
//
//	go run ./testdata/conditions DIR *.go *.s && go test -tags conditions -overlay DIR/overlay.json .
package main

import (
	"cmp"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"log"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

func main() {
	overlay := map[string]string{}
	for _, file := range os.Args[2:] {
		if name, ok := strings.CutSuffix(file, ".s"); ok {
			text, declarations := rewriteJumps(file)
			overlay[file], overlay["jumps_"+name+".go"] = filepath.Join(os.Args[1], file), filepath.Join(os.Args[1], "jumps_"+name+".go")
			write(overlay[file], text)
			write(overlay["jumps_"+name+".go"], declarations)
		} else if !strings.HasSuffix(file, "_test.go") {
			overlay[file] = filepath.Join(os.Args[1], filepath.Base(file))
			write(overlay[file], rewrite(file))
		}
	}
	text, _ := json.Marshal(map[string]any{"Replace": overlay})
	write(filepath.Join(os.Args[1], "overlay.json"), text)
}

func write(file string, text []byte) {
	if err := os.WriteFile(file, text, 0o644); err != nil {
		log.Fatal(err)
	}
}

// rewriteJumps has each way of a jump store zero, which changes no flag, and no register but R27 on arm64.
func rewriteJumps(file string) (text, declarations []byte) {
	src, err := os.ReadFile(file)
	if err != nil {
		log.Fatal(err)
	}
	left, store := "left_"+strings.TrimSuffix(file, ".s"), "\tMOVB $0, ·%s+%d(SB)\n"
	if strings.HasSuffix(file, "_arm64.s") {
		store = "\tMOVB ZR, ·%s+%d(SB)\n"
	}
	const conditional = `(?:J[A-LN-Z]\w*|B(?:EQ|NE|[HL][SIO]|C[SC]|MI|PL|V[SC]|[GL][ET])|[CT]BN?ZW?) +`
	named := regexp.MustCompile(`(^|[;)])\s*` + conditional)
	jump := regexp.MustCompile(`^\t(` + conditional + `(?:.*, )?)(\w+|2\(PC\))( +//.*)?\n`)
	var names []string
	unit, over := "", ""
	for line := range strings.Lines(string(src)) {
		if rest, ok := strings.CutPrefix(line, "TEXT "); ok {
			unit, _, _ = strings.Cut(strings.TrimPrefix(rest, "·"), "(")
		}
		m := jump.FindStringSubmatch(line)
		if code, _, _ := strings.Cut(line, "//"); m == nil && named.MatchString(code) {
			log.Fatal(file, ": a jump of another form: ", line)
		} else if m == nil {
			text, over = append(text, line+over...), ""
			continue
		}
		n := len(names)
		names = append(names, file+" "+unit+": "+strings.Join(strings.Fields(m[1]+m[2]), " "))
		if m[2] == "2(PC)" { // over the next line
			m[2], over = fmt.Sprint("over", n), fmt.Sprint("over", n, ":\n")
		}
		text = fmt.Appendf(text, "\t%staken%d\n"+store+"\tJMP passed%[2]d\ntaken%[2]d:\n", m[1], n, left, 2*n)
		text = fmt.Appendf(text, store+"\tJMP %s\npassed%d:\n", left, 2*n+1, m[2], n)
	}
	return text, fmt.Appendf(nil, "//go:build !purego\n\npackage fastp\n\nvar %s = [...][2]bool{%s}\n\nfunc init() { sawJumps(%[1]s[:], %#[3]v) }\n",
		left, strings.Repeat("{true, true}, ", len(names)), names)
}

func rewrite(file string) []byte {
	src, err := os.ReadFile(file)
	if err != nil {
		log.Fatal(err)
	}
	f, err := parser.ParseFile(token.NewFileSet(), file, src, 0)
	if err != nil {
		log.Fatal(err)
	}
	type insertion struct {
		at   token.Pos
		rank int // among those at one place
		text string
	}
	var insertions []insertion
	var names []string
	seen, where := "seen_"+strings.TrimSuffix(filepath.Base(file), ".go"), ""
	text := func(from, to token.Pos) string { return strings.Join(strings.Fields(string(src[from-1:to-1])), " ") }
	wrapped := map[ast.Expr]bool{}
	wrap := func(with string, e ast.Expr) {
		insertions = append(insertions, insertion{e.Pos(), len(names), fmt.Sprintf("%s(&%s[%d], ", with, seen, len(names))},
			insertion{e.End(), -1, ")"})
		names = append(names, where+": "+text(e.Pos(), e.End()))
		wrapped[e] = true
	}
	condition := func(e ast.Expr) { // the operands of !, && and || come by themselves
		e = ast.Unparen(e)
		b, _ := e.(*ast.BinaryExpr)
		if u, _ := e.(*ast.UnaryExpr); e != nil && !wrapped[e] && (u == nil || u.Op != token.NOT) && (b == nil || b.Op != token.LAND && b.Op != token.LOR) {
			wrap("sawCondition", e)
		}
	}
	var bits func(e ast.Expr) // as in a|b == 1
	bits = func(e ast.Expr) {
		if b, _ := ast.Unparen(e).(*ast.BinaryExpr); b != nil && (b.Op == token.AND || b.Op == token.OR || b.Op == token.AND_NOT) {
			if _, mask := b.Y.(*ast.BasicLit); !mask {
				for _, e := range []ast.Expr{b.X, b.Y} {
					wrap("sawBit", e)
					bits(e)
				}
			}
		}
	}
	block := func(head, body token.Pos) {
		insertions = append(insertions, insertion{body + 1, 0, fmt.Sprintf("sawBlock(&%s[%d]);", seen, len(names))})
		names = append(names, where+": "+text(head, body))
	}
	function := func(t *ast.FuncType, body *ast.BlockStmt) {
		block(t.Pos(), body.Lbrace)
		ast.Inspect(body, func(n ast.Node) bool {
			if r, ok := n.(*ast.ReturnStmt); ok && len(r.Results) > 0 && len(r.Results) == len(t.Results.List) {
				for i, e := range r.Results {
					if s := text(e.Pos(), e.End()); fmt.Sprint(t.Results.List[i].Type) == "bool" && s != "true" && s != "false" {
						condition(e)
					}
				}
			}
			_, other := n.(*ast.FuncLit)
			return !other
		})
	}
	for _, d := range f.Decls {
		where = filepath.Base(file)
		if d, ok := d.(*ast.FuncDecl); ok {
			where += " " + d.Name.Name
		}
		ast.Inspect(d, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.GenDecl:
				return n.Tok == token.VAR
			case *ast.FuncDecl:
				if n.Body != nil {
					function(n.Type, n.Body)
				}
			case *ast.FuncLit:
				function(n.Type, n.Body)
			case *ast.IfStmt:
				condition(n.Cond)
			case *ast.ForStmt:
				condition(n.Cond)
			case *ast.RangeStmt:
				block(n.Pos(), n.Body.Lbrace)
			case *ast.CaseClause:
				block(n.Pos(), n.Colon)
			case *ast.CommClause:
				block(n.Pos(), n.Colon)
			case *ast.SwitchStmt:
				for _, c := range n.Body.List {
					for _, e := range c.(*ast.CaseClause).List {
						if n.Tag == nil {
							condition(e)
						}
					}
				}
			case *ast.UnaryExpr:
				if n.Op == token.NOT {
					condition(n.X)
				}
			case *ast.BinaryExpr:
				switch n.Op {
				case token.LAND, token.LOR:
					condition(n.X)
					condition(n.Y)
				case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
					condition(n)
					bits(n.X)
				}
			}
			return true
		})
	}
	slices.SortStableFunc(insertions, func(a, b insertion) int { return cmp.Or(cmp.Compare(a.at, b.at), a.rank-b.rank) })
	var out []byte
	from := token.Pos(1)
	for _, i := range insertions {
		out = append(append(out, src[from-1:i.at-1]...), i.text...)
		from = i.at
	}
	return fmt.Appendf(append(out, src[from-1:]...), "\nvar %s [%d][2]bool\n\nfunc init() { sawFile(%[1]s[:], %#[3]v) }\n", seen, len(names), names)
}
