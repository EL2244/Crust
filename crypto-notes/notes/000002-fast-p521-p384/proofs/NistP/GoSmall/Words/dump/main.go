// dump PACKAGE ARCH[:SETTING] lean|json LIBRARY WANTED FILE..: prints the functions named in the file WANTED (f or T.m, and @name for a variable), with all
// that they use, as terms of Check/ReadWords.lean. The package is that which "go list" finds for ARCH (and a setting such as GOAMD64=v3), with the further FILEs. Go's own parser and
// type checker resolve names, types, constants and methods. Trusted. What is not listed here is printed as "other", which the parser refuses.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/constant"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

// A term: a constructor with its arguments, which are terms, lists, numbers or strings.
type term struct {
	tag  string
	args []any
}
type number string

func mk(tag string, args ...any) term { return term{tag, args} }
func chain(l []any) term {
	if len(l) == 0 {
		return mk("nil")
	}
	return mk("cons", l[0], chain(l[1:]))
}

var (
	asJSON      bool
	linked      = map[string]bool{}
	units       = os.Getenv("UNITS") != "" // the code of one target, which calls assembly
	walked      = map[types.Object]bool{}
	declared    = map[types.Object]ast.Node{} // constants and types of the package
	constrained = map[*token.File]bool{}
)

func show(x any) string {
	var parts []string
	switch x := x.(type) {
	case term:
		for _, a := range x.args {
			parts = append(parts, show(a))
		}
		switch {
		case x.tag == "" && asJSON: // a structure
			return "[" + strings.Join(parts, ",") + "]"
		case x.tag == "":
			return "⟨" + strings.Join(parts, ", ") + "⟩"
		case asJSON && len(parts) == 0:
			return show(x.tag)
		case asJSON:
			return "{" + show(x.tag) + ":[" + strings.Join(parts, ",") + "]}"
		case len(parts) == 0:
			return "." + x.tag
		}
		return "(." + x.tag + " " + strings.Join(parts, " ") + ")"
	case []any:
		for _, a := range x {
			parts = append(parts, show(a))
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case number:
		if x[0] == '-' && !asJSON {
			return "(" + string(x) + ")"
		}
		return string(x)
	case string:
		return fmt.Sprintf("%q", x)
	}
	return fmt.Sprint(x)
}

func check(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

var (
	fset         = token.NewFileSet()
	info         = &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, FileVersions: map[*ast.File]string{}}
	own, library *types.Package
	funcs        = map[string]*ast.FuncDecl{}
	vars         = map[string]ast.Expr{}
	fileOf       = map[string]*ast.File{}
	done         = map[string]bool{}
	foreign      string // assembly, and the names that directives link
	outF, outV   []any
	ids          map[types.Object]int
)

func typ(t types.Type) term {
	if n, ok := types.Unalias(t).(*types.Named); ok {
		if n.Obj().Pkg() == library && n.Obj().Name() == "uint128" {
			return mk("int", 128, false)
		}
		if n.Obj().Pkg() != own || n.Obj().Parent() != own.Scope() || n.TypeArgs().Len() > 0 {
			return mk("void")
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsBoolean != 0 {
			return mk("bool")
		}
		bits := map[types.BasicKind]int{types.Int: -64, types.UntypedInt: -64, types.Int64: -64, types.Int32: -32, types.Int16: -16, types.Int8: -8,
			types.Uint: 64, types.Uint64: 64, types.Uint32: 32, types.Uint16: 16, types.Uint8: 8}[u.Kind()]
		if bits != 0 {
			return mk("int", max(bits, -bits), bits < 0)
		}
	case *types.Array:
		return mk("array", u.Len(), typ(u.Elem()))
	case *types.Pointer:
		return mk("ptr", typ(u.Elem()))
	case *types.Slice:
		return mk("slice", typ(u.Elem()))
	case *types.Struct:
		var l []any
		for f := range u.Fields() {
			switch p := f.Type().Underlying().(type) {
			case *types.Pointer:
				if l = append(l, mk("void")); f.Embedded() {
					l[len(l)-1] = mk("embedded", types.TypeString(p.Elem(), types.RelativeTo(own)))
				}
			case *types.Slice:
				l = append(l, mk("void"))
			default:
				if l = append(l, typ(f.Type())); f.Name() == "pace" || f.Name() == "sve" { // these follow the core
					l[len(l)-1] = mk("void")
				}
			}
		}
		return mk("struct", types.TypeString(t, types.RelativeTo(own)), chain(l))
	}
	return mk("void")
}

func other(n ast.Node) term { return mk("other", fset.Position(n.Pos()).String()) }

func id(o types.Object) int {
	if _, ok := ids[o]; !ok {
		ids[o] = len(ids)
	}
	return ids[o]
}

// name is that under which a function is read: f, T.m, or that of the library's stand-in.
func name(f *types.Func) string {
	recv := f.Signature().Recv()
	switch {
	case f.Pkg() == library:
		return strings.ReplaceAll(f.Name(), "__", ".")
	case f.Pkg().Path() == "math/bits":
		return "bits." + f.Name()
	case f.Pkg() != own || f.Signature().Variadic() || f.Signature().TypeParams().Len()+f.Signature().RecvTypeParams().Len() > 0:
		return ""
	case recv == nil:
		return f.Name()
	}
	t := recv.Type()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	if n, ok := types.Unalias(t).(*types.Named); ok && !types.IsInterface(n) {
		return n.Obj().Name() + "." + f.Name()
	}
	return ""
}

func exprs(l []ast.Expr) term {
	var r []any
	for _, e := range l {
		r = append(r, expr(e))
	}
	return chain(r)
}

func optional(e ast.Expr) term {
	if e == nil {
		return mk("none")
	}
	return expr(e)
}

// path follows the fields, those that the text leaves out among them.
func path(x ast.Expr, index []int) (term, types.Type) {
	a, t := expr(x), info.TypeOf(x)
	for _, i := range index {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		a, t = mk("field", a, i), t.Underlying().(*types.Struct).Field(i).Type()
	}
	return a, t
}

var operators = map[token.Token]string{token.ADD: "add", token.SUB: "sub", token.MUL: "mul", token.QUO: "div", token.REM: "mod", token.AND: "and", token.OR: "or",
	token.XOR: "xor", token.SHL: "shl", token.SHR: "shr", token.AND_NOT: "andNot", token.LAND: "both", token.LOR: "either",
	token.EQL: "eq", token.NEQ: "ne", token.LSS: "lt", token.LEQ: "le", token.GTR: "gt", token.GEQ: "ge"}

func expr(e ast.Expr) term {
	if v := info.Types[e].Value; v != nil {
		if v.Kind() == constant.Bool {
			return mk("truth", constant.BoolVal(v))
		}
		if v = constant.ToInt(v); v.Kind() == constant.Int {
			return mk("num", typ(info.TypeOf(e)), number(v.ExactString()))
		}
		return other(e)
	}
	if info.Types[e].IsNil() {
		return mk("num", mk("void"), number("0"))
	}
	if t, ok := info.TypeOf(e).(*types.Basic); ok && t.Info()&types.IsUntyped != 0 && t.Kind() != types.UntypedBool {
		return other(e) // a shift in the count of a shift
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return expr(e.X)
	case *ast.Ident:
		if v, ok := info.Uses[e].(*types.Var); ok && v.Parent() == own.Scope() {
			global(v.Name())
			return mk("glob", v.Name())
		} else if ok && v.Pkg() != nil && v.Parent() != v.Pkg().Scope() {
			return mk("var", id(v))
		}
	case *ast.SelectorExpr:
		if s := info.Selections[e]; s != nil && s.Kind() == types.FieldVal {
			a, _ := path(e.X, s.Index())
			return a
		}
	case *ast.IndexExpr:
		return mk("index", expr(e.X), expr(e.Index))
	case *ast.SliceExpr:
		return mk("cut", expr(e.X), optional(e.Low), optional(e.High), optional(e.Max))
	case *ast.StarExpr:
		return mk("deref", expr(e.X))
	case *ast.UnaryExpr:
		if o := map[token.Token]string{token.AND: "addr", token.NOT: "not", token.SUB: "neg", token.XOR: "flip"}[e.Op]; o != "" {
			return mk(o, expr(e.X))
		}
	case *ast.BinaryExpr:
		return mk("bin", mk(operators[e.Op]), expr(e.X), expr(e.Y))
	case *ast.CompositeLit:
		var items []any
		t, k := info.TypeOf(e), int64(0)
		for _, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				s, ok := t.Underlying().(*types.Struct)
				if !ok {
					return other(e)
				}
				k, x = int64(slices.Index(slices.Collect(s.Fields()), info.Uses[kv.Key.(*ast.Ident)].(*types.Var))), kv.Value
			}
			if k < 0 {
				return other(e)
			}
			items, k = append(items, mk("item", k, expr(x))), k+1
		}
		return mk("lit", typ(t), chain(items))
	case *ast.CallExpr:
		f := ast.Unparen(e.Fun)
		if info.Types[f].IsType() {
			return mk("conv", typ(info.TypeOf(f)), expr(e.Args[0]))
		}
		var called types.Object
		recv, key := mk("none"), ""
		switch f := f.(type) {
		case *ast.Ident:
			switch g := info.Uses[f].(type) {
			case *types.Builtin:
				if slices.Contains([]string{"len", "min", "max", "clear", "copy"}, g.Name()) {
					return mk("builtIn", mk(g.Name()), exprs(e.Args))
				}
			case *types.Func:
				if key, called = name(g), g; g.Pkg() == library && funcs[key].Body == nil {
					return mk("builtIn", mk(key), exprs(e.Args))
				}
			}
		case *ast.SelectorExpr:
			g, _ := info.Uses[f.Sel].(*types.Func)
			called = g
			if s := info.Selections[f]; s == nil && g != nil {
				key = name(g)
			} else if x, ok := f.X.(*ast.SelectorExpr); ok && slices.Contains([]string{"var encoding/binary.BigEndian encoding/binary.bigEndian", "var encoding/binary.LittleEndian encoding/binary.littleEndian"}, info.Uses[x.Sel].String()) {
				key = "binary." + x.Sel.Name + "." + f.Sel.Name
			} else if s != nil && s.Kind() == types.MethodVal {
				a, t := path(f.X, s.Index()[:len(s.Index())-1])
				_, has := t.Underlying().(*types.Pointer)
				_, wants := g.Signature().Recv().Type().(*types.Pointer)
				if recv, key = a, name(g); wants && !has {
					recv = mk("addr", a)
				} else if has && !wants {
					recv = mk("deref", a)
				}
			}
		}
		if g := funcs[key]; key != "" && g != nil && !e.Ellipsis.IsValid() && (info.Defs[g.Name].Pkg() == own) == (called.Pkg() == own) {
			args := exprs(e.Args)
			function(key)
			return mk("call", key, recv, args)
		}
	}
	return other(e)
}

// target is a variable that is declared here, the blank one, or an expression.
func target(e ast.Expr) term {
	if x, ok := e.(*ast.Ident); e == nil || ok && x.Name == "_" {
		return mk("none")
	} else if ok && info.Defs[x] != nil {
		return mk("new", id(info.Defs[x]))
	}
	return expr(e)
}

func stmts(l []ast.Stmt) term {
	var r []any
	for _, s := range l {
		r = append(r, stmt(s))
	}
	return chain(r)
}

func stmt(s ast.Stmt) term {
	switch s := s.(type) {
	case nil:
		return mk("none")
	case *ast.BlockStmt:
		return mk("block", stmts(s.List))
	case *ast.ExprStmt:
		return mk("run", expr(s.X))
	case *ast.BranchStmt:
		if o := map[token.Token]string{token.BREAK: "brk", token.CONTINUE: "cont"}[s.Tok]; o != "" && s.Label == nil {
			return mk(o)
		}
	case *ast.DeclStmt:
		d := s.Decl.(*ast.GenDecl)
		if d.Tok == token.CONST {
			return mk("none")
		}
		if v, ok := d.Specs[0].(*ast.ValueSpec); ok && len(d.Specs) == 1 && v.Values == nil {
			var l []any
			for _, x := range v.Names {
				l = append(l, id(info.Defs[x]))
			}
			return mk("decl", l, typ(info.TypeOf(v.Type)))
		}
	case *ast.IfStmt:
		return mk("ite", stmt(s.Init), expr(s.Cond), stmt(s.Body), stmt(s.Else))
	case *ast.ReturnStmt:
		return mk("ret", exprs(s.Results))
	case *ast.RangeStmt:
		if s.Tok != token.ASSIGN {
			return mk("range", target(s.Key), target(s.Value), expr(s.X), stmt(s.Body))
		}
	case *ast.ForStmt:
		if s.Cond != nil {
			return mk("loop", stmt(s.Init), expr(s.Cond), stmt(s.Post), stmt(s.Body))
		}
	case *ast.IncDecStmt:
		return mk("change", mk(map[token.Token]string{token.INC: "add", token.DEC: "sub"}[s.Tok]), expr(s.X), mk("num", typ(info.TypeOf(s.X)), 1))
	case *ast.AssignStmt:
		if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
			return mk("change", mk(operators[s.Tok-token.ADD_ASSIGN+token.ADD]), expr(s.Lhs[0]), expr(s.Rhs[0]))
		}
		var l []any
		for _, x := range s.Lhs {
			l = append(l, target(x))
		}
		return mk("assign", s.Tok == token.DEFINE, chain(l), exprs(s.Rhs))
	}
	return other(s)
}

// assembly says that the function has no body, a TEXT in the assembly, and no other link.
func assembly(key string) bool {
	return units && funcs[key] != nil && funcs[key].Body == nil && !linked[key] && strings.Contains(foreign, "\nTEXT ·"+key+"(SB)")
}

// used refuses directives, but for those that change no value, other versions of the language, and names that are known outside Go.
func used(key string) {
	f := fileOf[key]
	if f == nil || done[key] {
		return
	}
	if info.FileVersions[f] != own.GoVersion() || version.Compare(own.GoVersion(), "go1.22") < 0 {
		check(fmt.Errorf("%s: version of Go", key))
	}
	if regexp.MustCompile("·" + regexp.QuoteMeta(key) + "\\b").MatchString(foreign) && !assembly(key) {
		check(fmt.Errorf("%s: linked", key))
	}
	for _, g := range f.Comments {
		for _, c := range g.List {
			w := strings.Fields(c.Text)[0]
			if (strings.HasPrefix(w, "//go:") || slices.Contains([]string{"//line", "/*line", "//export", "//extern"}, w)) &&
				!slices.Contains([]string{"//go:build", "//go:noescape", "//go:noinline", "//go:nosplit", "//go:generate"}, w) {
				check(fmt.Errorf("%s: directive", key))
			}
		}
	}
}

// everywhere refuses what differs between targets: names from files with build constraints, unsafe, and all of runtime but the question for arm64.
func everywhere(n ast.Node) {
	ast.Inspect(n, func(n ast.Node) bool {
		if b, ok := n.(*ast.BinaryExpr); ok && (b.Op == token.EQL || b.Op == token.NEQ) && types.ExprString(b.Y) == `"arm64"` {
			if x, ok := b.X.(*ast.SelectorExpr); ok && info.Uses[x.Sel].Pkg().Path() == "runtime" && x.Sel.Name == "GOARCH" {
				return false
			}
		}
		x, _ := n.(*ast.Ident)
		o := info.Uses[x]
		if o == nil || o.Pkg() == nil || walked[o] {
			return true
		}
		walked[o] = true
		_, isConstant := o.(*types.Const)
		if p := o.Pkg().Path(); p == "unsafe" || p == "runtime" || constrained[fset.File(o.Pos())] || isConstant && o.Pkg() != own && p != "math" && p != "math/bits" {
			check(fmt.Errorf("%s: not the same for all targets", x.Name))
		}
		if d := declared[o]; d != nil {
			everywhere(d)
		}
		return true
	})
}

func global(x string) {
	if used(x); done[x] {
		return
	}
	done[x] = true
	if vars[x] != nil {
		everywhere(vars[x])
	}
	v := mk("other", x)
	if e, ok := vars[x].(*ast.CompositeLit); ok && types.Identical(info.TypeOf(e), own.Scope().Lookup(x).Type()) {
		v = expr(e)
	}
	outV = append(outV, mk("", x, v))
}

func function(key string) {
	if used(key); done[key] || funcs[key] == nil {
		return
	}
	done[key] = true
	outer := ids
	ids = map[types.Object]int{}
	d := funcs[key]
	everywhere(d)
	sig := info.Defs[d.Name].(*types.Func).Signature()
	list := func(l ...*types.Var) (r []any) {
		for _, v := range l {
			if v != nil {
				r = append(r, mk("", id(v), typ(v.Type())))
			}
		}
		return r
	}
	recv, params, results, body := list(sig.Recv()), list(slices.Collect(sig.Params().Variables())...), list(slices.Collect(sig.Results().Variables())...), other(d)
	if d.Body != nil {
		body = stmts(d.Body.List)
	} else if assembly(key) {
		body = mk("none")
	}
	outF = append(outF, mk("", key, recv, params, results, sig.Results().Len() > 0 && sig.Results().At(0).Name() != "", body))
	ids = outer
}

func main() {
	dir, lib, wanted := os.Args[1], os.Args[4], os.Args[5]
	arch, setting, _ := strings.Cut(os.Args[2], ":")
	if x, _ := exec.Command("go", "env", "GOEXPERIMENT").Output(); len(x) != 1 {
		check(fmt.Errorf("GOEXPERIMENT"))
	}
	asJSON = os.Args[3] == "json"
	cmd := exec.Command("go", "list", "-export", "-deps", "-json", ".", "math/bits", "encoding/binary", "runtime")
	cmd.Dir, cmd.Env, cmd.Stderr = dir, append(os.Environ(), "GOOS=linux", "GOARCH="+arch, "CGO_ENABLED=0", "GOFLAGS=-tags=", "GOAMD64=v1", "GOARM64=v8.0", "GOWORK=off", setting), os.Stderr
	out, err := cmd.Output()
	check(err)
	export, names, language := map[string]string{}, []string{}, ""
	for d := json.NewDecoder(bytes.NewReader(out)); d.More(); {
		var p struct {
			ImportPath, Export, Dir string
			GoFiles, SFiles, HFiles []string
			Module                  struct {
				GoVersion string
				Main      bool
			}
			DepOnly bool
		}
		check(d.Decode(&p))
		if export[p.ImportPath] = p.Export; p.Module.Main && !p.DepOnly {
			for _, f := range p.GoFiles {
				names = append(names, filepath.Join(p.Dir, f))
			}
			for _, f := range append(p.SFiles, p.HFiles...) {
				text, err := os.ReadFile(filepath.Join(p.Dir, f))
				check(err)
				foreign += string(text)
			}
			language = "go" + p.Module.GoVersion
		}
	}
	conf := types.Config{GoVersion: language, Sizes: types.SizesFor("gc", arch),
		Importer: importer.ForCompiler(fset, "gc", func(p string) (io.ReadCloser, error) { return os.Open(export[p]) })}
	var seen []string
	read := func(path string, names []string, more string) *types.Package {
		var files []*ast.File
		for _, n := range names {
			text, err := os.ReadFile(n)
			check(err)
			f, err := parser.ParseFile(fset, filepath.Base(n), string(text)+more, parser.ParseComments|parser.SkipObjectResolution)
			check(err)
			files, seen = append(files, f), append(seen, filepath.Base(n))
			for _, m := range regexp.MustCompile("//go:linkname\\s+(\\S+)[ \t]*(?:\\S*\\.)?(\\S*)").FindAllStringSubmatch(string(text), -1) {
				foreign += "·" + m[1] + " ·" + m[2] + " "
				linked[m[1]], linked[m[2]] = true, true
			}
			constrained[fset.File(f.Pos())] = strings.Contains(string(text), "//go:build") || strings.Contains(string(text), "+build") || strings.Contains(filepath.Base(n), "_") && !slices.Contains(os.Args[6:], n)
			if rest, ok := strings.CutPrefix(string(text), "//go:build purego || !arm64\n"); ok && units && !strings.Contains(rest, "build ") && filepath.Base(n) == "invert_other.go" {
				constrained[fset.File(f.Pos())] = false
			}
			if rest, ok := strings.CutPrefix(string(text), "//go:build !purego\n"); ok && !strings.Contains(rest, "build ") && regexp.MustCompile("^[a-z0-9]+_"+arch+".go$").MatchString(filepath.Base(n)) {
				constrained[fset.File(f.Pos())] = false // in all builds for this architecture but purego, which dump.sh compares
			}
		}
		p, err := conf.Check(path, fset, files, info)
		check(err)
		if more != "" {
			library = p
		} else {
			own = p
		}
		for _, f := range files {
			for _, d := range f.Decls {
				if g, ok := d.(*ast.FuncDecl); ok {
					k := name(info.Defs[g.Name].(*types.Func))
					if funcs[k] != nil && k != "" && k != "init" && k != "_" {
						check(fmt.Errorf("%s: two functions", k))
					}
					funcs[k], fileOf[k] = g, f
				} else if g := d.(*ast.GenDecl); g.Tok == token.CONST || g.Tok == token.TYPE {
					ast.Inspect(g, func(n ast.Node) bool {
						if x, ok := n.(*ast.Ident); ok && info.Defs[x] != nil && info.Defs[x].Parent() == p.Scope() {
							declared[info.Defs[x]] = g
						}
						return true
					})
				} else if g.Tok == token.VAR {
					for _, s := range g.Specs {
						for i, x := range s.(*ast.ValueSpec).Names {
							if v := s.(*ast.ValueSpec).Values; len(v) == len(s.(*ast.ValueSpec).Names) {
								vars[x.Name], fileOf[x.Name] = v[i], f
							}
						}
					}
				}
			}
		}
		return p
	}
	read("include", []string{lib}, "\ntype uint128 uint64\nfunc bit(uint64) uint64\nfunc trailing(uint64) int\nfunc leading(uint64) int\n")
	read("own", append(names, os.Args[6:]...), "")
	for x, o := range info.Defs { // the further files hide no name of Go and no method of an embedded type
		if o == nil || o.Pkg() != own || !slices.ContainsFunc(os.Args[6:], func(n string) bool { return filepath.Base(n) == fset.File(o.Pos()).Name() }) {
			continue
		}
		hides := o.Parent() == own.Scope() && types.Universe.Lookup(x.Name) != nil
		if g, ok := o.(*types.Func); ok && g.Signature().Recv() != nil {
			t := g.Signature().Recv().Type()
			if p, ok := t.(*types.Pointer); ok {
				t = p.Elem()
			}
			found, _, _ := types.LookupFieldOrMethod(t.Underlying(), true, own, x.Name)
			hides = found != nil
		}
		if hides {
			check(fmt.Errorf("%s: hides another", x.Name))
		}
	}
	text, err := os.ReadFile(wanted)
	check(err)
	for _, w := range strings.Fields(string(text)) {
		f, g, ok := strings.Cut(w, "@")
		if ok {
			global(g)
		}
		function(f)
	}
	if asJSON {
		fmt.Println(show(mk("", outV, outF)))
		return
	}
	space := strings.ToUpper(arch[:1]) + arch[1:]
	fmt.Printf("-- Written by dump/main.go. Do not edit.\n-- %s\nimport NistP.GoSmall.Check.ReadWords\nset_option maxRecDepth 100000\nnamespace NistP.GoSmall.Words.%s\n\n", strings.Join(seen, " "), space)
	var all [2][]string
	for i, l := range [2][]any{outV, outF} {
		for _, x := range l {
			n := "«" + x.(term).args[0].(string) + "»"
			all[i] = append(all[i], n)
			fmt.Printf("def %s : %s := %s\n", n, []string{"String × X", "Decl"}[i], show(x))
		}
	}
	fmt.Printf("\ndef package : Package := ⟨[%s],\n  [%s]⟩\n\nend NistP.GoSmall.Words.%s\n", strings.Join(all[0], ", "), strings.Join(all[1], ", "), space)
}
