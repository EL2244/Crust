// lint DIR [READ] prints what the proofs take for granted about the package in DIR, a line for each finding, for amd64 and arm64.
// check.sh compares the lines with lint.txt. READ names a file with the functions that theorems read, as f or T.m.
//
//	files      the files of each build; they are the same at GOAMD64=v1 to v4 and GOARM64=v8.0, v8.2 and v9.0
//	directive  comments that the toolchain reads
//	name       a declaration that hides a name of the language or of an imported package
//	build      a name in a file of every build that is declared in a file of some builds only
//	form       generics, maps, floating point, recover, goroutines, iterators and some method values, which this program does not follow
//	uses       the names of other packages
//	order      a read of memory beside a call that may write it, where Go leaves the order open
//	store      a store to a variable of the package or to a field of a type of constants, or the address of one; stores through copies of pointers and slices are not seen
//	clears     the places where registers, the stack, scalars or the word of drain are cleared
//	unread     the SHA-256 of each function that no theorem reads or that erases secrets, and of each variable and constant of the package with its value
//	key        the statements outside modulus.go that name limbs, the form in which a key holds its scalars
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/printer"
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var constant = []string{"curve", "modulus", "shape", "format", "units", "pace", "pairing", "trioFormat", "config", "dimensions", "comb"}

// No theorem says all that these do.
var pinned = []string{"init", "secretly", "erasing", "wipeStack", "wipeNear", "retain", "generator.wipe", "planes.clear", "pairs.clear", "trios.clear", "curve.generateKey", "PrivateKey.Sign", "PrivateKey.Equal", "PrivateKey.point", "PrivateKey.PublicKey", "PrivateKey.sign", "PrivateKey.public", "PrivateKey.PublicKeyBytes", "PrivateKey.makePoint", "ifmaFormats", "pin", "unpin",
	"NewPrivateKey", "curve.multiple", "PrivateKey.times", "planes.mul", "planes.products", "planes.sqr", "planes.add", "planes.sub", "planes.mov", "planes.run"}

var lines = map[string]bool{}

func say(format string, a ...any) { lines[strings.TrimSpace(fmt.Sprintf(format, a...))] = true }

func list(dir string, env []string, args ...string) string {
	c := exec.Command("go", append([]string{"list"}, args...)...)
	c.Dir, c.Env, c.Stderr = dir, append(os.Environ(), append(env, "GOOS=linux", "CGO_ENABLED=1", "GOFLAGS=")...), os.Stderr
	out, err := c.Output()
	if err != nil {
		panic(err)
	}
	return strings.TrimSpace(string(out))
}

func main() {
	dir, read := os.Args[1], map[string]bool{}
	if len(os.Args) > 2 {
		b, err := os.ReadFile(os.Args[2])
		if err != nil {
			panic(err)
		}
		for _, f := range strings.Fields(string(b)) {
			read[f] = true
		}
	}
	const form = "go {{.GoFiles}} s {{.SFiles}} ignored {{.IgnoredGoFiles}} {{.IgnoredOtherFiles}} cgo {{.CgoFiles}} {{.CFiles}} {{.CXXFiles}} h {{.HFiles}} syso {{.SysoFiles}} embed {{.EmbedFiles}} imports {{.Imports}} go {{.Module.GoVersion}}"
	tests := regexp.MustCompile(" ?\\w+_test\\.go")
	builds, common := map[string][]string{}, map[string]int{}
	for arch, levels := range map[string][]string{"amd64": {"GOAMD64=v1", "GOAMD64=v2", "GOAMD64=v3", "GOAMD64=v4"}, "arm64": {"GOARM64=v8.0", "GOARM64=v8.2", "GOARM64=v9.0"}} {
		for _, level := range levels { // equal lists give one line
			say("files %s %s", arch, strings.ReplaceAll(tests.ReplaceAllString(list(dir, []string{"GOARCH=" + arch, level}, "-f", form), ""), "[ ", "["))
			say("files %s needs %s", arch, list(dir, []string{"GOARCH=" + arch, level}, "-deps", "-f", "{{if and (not .Standard) .DepOnly}}{{.ImportPath}} {{.Module}} {{.Module.Sum}} {{.GoFiles}} {{.SFiles}}{{end}}"))
		}
		builds[arch] = strings.Fields(list(dir, []string{"GOARCH=" + arch}, "-f", "{{join .GoFiles \" \"}}"))
		for _, f := range builds[arch] {
			if b, _ := os.ReadFile(dir + "/" + f); !bytes.Contains(b, []byte("go:build")) {
				common[f]++
			}
		}
	}
	all, _ := filepath.Glob(dir + "/*")
	for _, f := range all {
		if b, err := os.ReadFile(f); err == nil && !strings.HasSuffix(f, "_test.go") && (strings.HasSuffix(f, ".go") || strings.HasSuffix(f, ".s") || strings.HasSuffix(f, ".h")) {
			form := "(?m)^.*//go:no.*(\n//.*)*\nfunc [^{\n]*|^.*(//go:|//line |/\\*line |//export|//extern|\\+build).*"
			if !strings.HasSuffix(f, ".go") {
				form = "(?m)^.*(//go:|\\+build|GO(AMD64|ARM64|OS|ARCH)_).*|^.*#.*"
				b = regexp.MustCompile("(?m)^#define .*").ReplaceAll(b, nil)
			} else if name := filepath.Base(f); !slices.Contains(builds["amd64"], name) && !slices.Contains(builds["arm64"], name) {
				say("unread %s file %x", name, sha256.Sum256(regexp.MustCompile("(?m)^\\s*// .*\n").ReplaceAll(b, nil)))
			}
			for _, d := range regexp.MustCompile(form).FindAll(b, -1) {
				say("directive %s %s", filepath.Base(f), strings.Join(strings.Fields(string(d)), " "))
			}
		}
	}
	mod, _ := os.ReadFile(dir + "/go.mod")
	say("files go.mod %s", strings.Join(strings.Fields(string(mod)), " "))
	for arch, files := range builds {
		check(dir, arch, files, common, read)
	}
	fmt.Println(strings.Join(slices.Sorted(maps.Keys(lines)), "\n"))
}

// An atom names memory: V a variable, F a field, E the elements of arrays and slices of a type, P what pointers to a type point to.
type atoms map[any]bool

func (a atoms) add(b atoms) atoms { maps.Copy(a, b); return a }
func (a atoms) meets(b atoms) bool {
	for x := range a {
		if b[x] {
			return true
		}
	}
	return false
}

type checker struct {
	*types.Info
	pkg     *types.Package
	fset    *token.FileSet
	pointed map[any]bool              // variables, fields and elements whose address is taken
	shared  map[types.Object]bool     // variables that a function other than their own assigns
	home    map[types.Object]ast.Node // the function that declares a variable
	bodies  map[any]ast.Node          // of *types.Func and *ast.FuncLit
	values  []any                     // functions that are used as values
	writes  map[ast.Node]atoms
}

var known []types.Type

// key is the same for types whose pointers convert to each other.
func key(kind string, t types.Type) string {
	i := slices.IndexFunc(known, func(u types.Type) bool { return types.IdenticalIgnoreTags(u, t.Underlying()) })
	if i < 0 {
		i, known = len(known), append(known, t.Underlying())
	}
	return fmt.Sprint(kind, i)
}

type field struct {
	atom string
	typ  types.Type
}

func fieldOf(t types.Type, i int) field {
	return field{fmt.Sprint(key("F", t), ".", i), t.Underlying().(*types.Struct).Field(i).Type()}
}

// contents are the atoms that lie within a value of the type.
func (c *checker) contents(t types.Type) atoms {
	a := atoms{}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			a.add(c.named(fieldOf(t, i).atom, u.Field(i).Type()))
		}
	case *types.Array:
		a.add(c.named(key("E", u.Elem()), u.Elem()))
	}
	return a
}

func (c *checker) named(x any, t types.Type) atoms {
	a := c.contents(t)
	a[x] = true
	if c.pointed[x] {
		a[key("P", t)] = true
	}
	return a
}

func elem(t types.Type) types.Type {
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		return elem(u.Elem())
	case *types.Slice:
		return u.Elem()
	case *types.Array:
		return u.Elem()
	}
	return types.Typ[types.Byte]
}

func is[T types.Type](t types.Type) bool { _, ok := t.Underlying().(T); return ok }

// place says which memory the expression denotes: its own atom, and the variable in which it lies if no pointer leads to it.
func (c *checker) place(e ast.Expr) (x any, root *types.Var) {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v, ok := c.ObjectOf(e).(*types.Var); ok {
			return v, v
		}
	case *ast.SelectorExpr:
		if s := c.Selections[e]; s != nil && s.Kind() == types.FieldVal {
			if !s.Indirect() {
				_, root = c.place(e.X)
			}
			fields := path(s)
			return fields[len(fields)-1].atom, root
		} else if v, ok := c.Uses[e.Sel].(*types.Var); ok {
			return v, v
		}
	case *ast.IndexExpr:
		if t := c.TypeOf(e.X); !is[*types.Signature](t) {
			if is[*types.Array](t) {
				_, root = c.place(e.X)
			}
			return key("E", elem(t)), root
		}
	case *ast.StarExpr:
		return key("P", c.TypeOf(e)), nil
	}
	return nil, nil
}

// memory are the atoms of a place, or none if no call can reach it.
func (c *checker) memory(e ast.Expr) atoms {
	x, root := c.place(e)
	if x == nil || root != nil && c.home[root] != nil && !c.pointed[root] && !c.shared[root] {
		return atoms{}
	}
	a := c.named(x, c.TypeOf(e))
	if root != nil {
		a[root] = true
	}
	return a
}

// inside says whether the place lies within one of the fields or behind a variable of the package.
func (c *checker) inside(e ast.Expr, fields atoms) bool {
	x, _ := c.place(e)
	switch n := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok := x.(*types.Var)
		return ok && c.home[v] == nil
	case *ast.SelectorExpr:
		return fields[x] || c.Selections[n] != nil && !c.Selections[n].Indirect() && c.inside(n.X, fields)
	case *ast.IndexExpr:
		return c.inside(n.X, fields) // what a slice or a pointer in such a field leads to counts as well
	case *ast.UnaryExpr:
		return c.inside(n.X, fields)
	case *ast.StarExpr:
		return c.inside(n.X, fields)
	case *ast.SliceExpr:
		return c.inside(n.X, fields)
	}
	return false
}

// path lists the fields that a selection passes on its way, the embedded ones too.
func path(s *types.Selection) (fields []field) {
	t, index := s.Recv(), s.Index()
	if s.Kind() != types.FieldVal {
		index = index[:len(index)-1]
	}
	for _, i := range index {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		f := fieldOf(t, i)
		fields, t = append(fields, f), f.typ
	}
	return fields
}

// addressed returns the operand whose address n takes, also for a method with a pointer receiver or a slice of an array.
func (c *checker) addressed(n ast.Node) (x any, root *types.Var) {
	switch n := n.(type) {
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			return c.place(n.X)
		}
	case *ast.SliceExpr:
		if is[*types.Array](c.TypeOf(n.X)) {
			return c.place(n.X)
		}
	case *ast.SelectorExpr:
		if s := c.Selections[n]; s != nil && s.Kind() == types.MethodVal && is[*types.Pointer](s.Obj().(*types.Func).Signature().Recv().Type()) {
			x, root = c.place(n.X)
			t := s.Recv()
			for _, f := range path(s) {
				if is[*types.Pointer](t) {
					root = nil
				}
				x, t = f.atom, f.typ
			}
			if !is[*types.Pointer](t) {
				return x, root
			}
		}
	}
	return nil, nil
}

// targets lists the left sides of a statement.
func targets(n ast.Node) []ast.Expr {
	switch n := n.(type) {
	case *ast.AssignStmt:
		return n.Lhs
	case *ast.IncDecStmt:
		return []ast.Expr{n.X}
	case *ast.RangeStmt:
		return slices.DeleteFunc([]ast.Expr{n.Key, n.Value}, func(e ast.Expr) bool { return e == nil })
	}
	return nil
}

// within visits the nodes of a function but those of the literals in it.
func within(f ast.Node, visit func(ast.Node)) {
	ast.Inspect(f, func(n ast.Node) bool {
		if _, lit := n.(*ast.FuncLit); n == nil || lit && n != f {
			return false
		}
		visit(n)
		return true
	})
}

// reach is what a function outside the text can write through a value of the type.
func (c *checker) reach(t types.Type) atoms {
	a, seen := atoms{}, map[string]bool{}
	var visit func(t types.Type)
	visit = func(t types.Type) {
		if k := key("", t); seen[k] {
			return
		} else {
			seen[k] = true
		}
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			a.add(c.contents(u.Elem()))[key("P", u.Elem())] = true
			visit(u.Elem())
		case *types.Slice:
			a.add(c.named(key("E", u.Elem()), u.Elem()))
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				visit(f.Type())
			}
		case *types.Signature:
			a.add(c.called(u))
		case *types.Interface:
			for g, body := range c.bodies {
				if g, ok := g.(*types.Func); ok && g.Signature().Recv() != nil && u.NumMethods() > 0 && types.Implements(g.Signature().Recv().Type(), u) {
					a.add(c.writes[body])
				}
			}
			if u.NumMethods() == 0 {
				for x := range c.pointed {
					a[x] = true
				}
			}
		}
	}
	visit(t)
	return a
}

func (c *checker) called(s *types.Signature) atoms {
	a := atoms{}
	for _, f := range c.values {
		t, _ := f.(*types.Func)
		if t != nil && types.Identical(types.NewSignatureType(nil, nil, nil, t.Signature().Params(), t.Signature().Results(), t.Signature().Variadic()), s) ||
			t == nil && types.Identical(c.TypeOf(f.(*ast.FuncLit)), s) {
			a.add(c.writes[c.bodies[f]])
		}
	}
	return a
}

// effect is what the call itself may write.
func (c *checker) effect(call *ast.CallExpr) atoms {
	a, fun := atoms{}, ast.Unparen(call.Fun)
	tv := c.Types[fun]
	if tv.IsType() {
		return a
	}
	if id, ok := fun.(*ast.Ident); ok && tv.IsBuiltin() {
		if id.Name == "copy" || id.Name == "clear" || id.Name == "append" {
			a.add(c.named(key("E", elem(c.TypeOf(call.Args[0]))), elem(c.TypeOf(call.Args[0]))))
		}
		return a
	}
	var f *types.Func
	switch e := fun.(type) {
	case *ast.FuncLit:
		return a.add(c.writes[e])
	case *ast.Ident:
		f, _ = c.Uses[e].(*types.Func)
	case *ast.SelectorExpr:
		f, _ = c.Uses[e.Sel].(*types.Func)
	}
	switch {
	case f == nil:
		a.add(c.called(tv.Type.Underlying().(*types.Signature)))
	case f.Signature().Recv() != nil && is[*types.Interface](f.Signature().Recv().Type()):
		for g, body := range c.bodies {
			if g, ok := g.(*types.Func); ok && g.Name() == f.Name() && g.Signature().Recv() != nil {
				a.add(c.writes[body])
			}
		}
	case c.bodies[f.Origin()] != nil:
		return a.add(c.writes[c.bodies[f.Origin()]])
	}
	for _, x := range call.Args { // assembly, other packages, and values that may stand for them
		a.add(c.reach(c.TypeOf(x)))
	}
	if e, ok := fun.(*ast.SelectorExpr); ok && f != nil && f.Signature().Recv() != nil && !is[*types.Interface](f.Signature().Recv().Type()) {
		a.add(c.reach(c.TypeOf(e.X))).add(c.memory(e.X))
	}
	return a
}

// side evaluates operands whose order is open. It returns what they read and what their calls write.
func (c *checker) side(at ast.Node, where string, ordered bool, parts ...ast.Expr) (reads, writes atoms) {
	reads, writes = atoms{}, atoms{}
	for _, p := range parts {
		if p != nil {
			r, w := c.operand(p, where, true)
			if !ordered && (r.meets(writes) || w.meets(reads)) {
				say("order %s: %s", where, c.text(at))
			}
			reads.add(r)
			writes.add(w)
		}
	}
	return reads, writes
}

// operand is side for one expression; if value is false, only its address is computed.
func (c *checker) operand(e ast.Expr, where string, value bool) (reads, writes atoms) {
	reads, writes = atoms{}, atoms{}
	if tv := c.Types[e]; tv.Value != nil || tv.IsType() {
		return
	}
	address := func(x ast.Expr, others ...ast.Expr) { // x is not read, but what leads to it
		r, w := c.operand(x, where, false)
		reads, writes = c.side(e, where, false, others...)
		if r.meets(writes) || w.meets(reads) {
			say("order %s: %s", where, c.text(e))
		}
		reads.add(r)
		writes.add(w)
	}
	switch n := e.(type) {
	case *ast.ParenExpr:
		return c.operand(n.X, where, value)
	case *ast.BinaryExpr:
		return c.side(n, where, n.Op == token.LAND || n.Op == token.LOR, n.X, n.Y)
	case *ast.UnaryExpr:
		return c.operand(n.X, where, n.Op != token.AND)
	case *ast.KeyValueExpr:
		return c.operand(n.Value, where, true)
	case *ast.CompositeLit:
		return c.side(n, where, false, n.Elts...)
	case *ast.TypeAssertExpr:
		return c.operand(n.X, where, true)
	case *ast.StarExpr:
		reads, writes = c.operand(n.X, where, true)
	case *ast.SliceExpr:
		if is[*types.Array](c.TypeOf(n.X)) {
			address(n.X, n.Low, n.High, n.Max)
			return
		}
		return c.side(n, where, false, n.X, n.Low, n.High, n.Max)
	case *ast.IndexExpr:
		if is[*types.Array](c.TypeOf(n.X)) {
			address(n.X, n.Index)
		} else {
			reads, writes = c.side(n, where, false, n.X, n.Index)
		}
	case *ast.SelectorExpr:
		if s := c.Selections[n]; s != nil {
			fields := path(s)
			x, _ := c.addressed(n)
			whole := s.Kind() != types.FieldVal && x == nil // the receiver is copied
			reads, writes = c.operand(n.X, where, is[*types.Pointer](s.Recv()) || whole && len(fields) == 0)
			if _, root := c.place(n.X); s.Indirect() || root == nil || len(c.memory(n.X)) > 0 {
				for i, f := range fields {
					if is[*types.Pointer](f.typ) && (i+1 < len(fields) || s.Kind() != types.FieldVal) || whole && i+1 == len(fields) {
						reads.add(c.named(f.atom, f.typ))
					}
				}
			}
			last := s.Recv()
			if len(fields) > 0 {
				last = fields[len(fields)-1].typ
			}
			if p, ok := last.Underlying().(*types.Pointer); ok && whole && !is[*types.Pointer](s.Obj().(*types.Func).Signature().Recv().Type()) {
				reads.add(c.contents(p.Elem()))[key("P", p.Elem())] = true
			}
		}
	case *ast.CallExpr:
		if id, ok := n.Fun.(*ast.Ident); ok && c.Types[id].IsBuiltin() && (id.Name == "len" || id.Name == "cap") && !is[*types.Slice](c.TypeOf(n.Args[0])) {
			return c.operand(n.Args[0], where, false)
		}
		reads, writes = c.side(n, where, false, append([]ast.Expr{n.Fun}, n.Args...)...)
		if c.Types[n.Fun].IsType() && !is[*types.Pointer](c.TypeOf(n)) && !is[*types.Slice](c.TypeOf(n)) && is[*types.Slice](c.TypeOf(n.Args[0])) {
			reads.add(c.named(key("E", elem(c.TypeOf(n.Args[0]))), elem(c.TypeOf(n.Args[0]))))
		}
		writes.add(c.effect(n))
		return
	}
	if value {
		reads.add(c.memory(e))
	}
	return
}

func (c *checker) text(n ast.Node) string {
	var b bytes.Buffer
	printer.Fprint(&b, c.fset, n)
	return strings.Join(strings.Fields(b.String()), " ")
}

func check(dir, arch string, names []string, common map[string]int, read map[string]bool) {
	exports := map[string]string{}
	for _, l := range strings.Split(list(dir, []string{"GOARCH=" + arch}, "-export", "-deps", "-f", "{{.ImportPath}} {{.Export}}"), "\n") {
		p, e, _ := strings.Cut(l, " ")
		exports[p] = e
	}
	c := &checker{Info: &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Implicits: map[ast.Node]types.Object{},
		Selections: map[*ast.SelectorExpr]*types.Selection{}}, fset: token.NewFileSet(), pointed: map[any]bool{}, shared: map[types.Object]bool{},
		home: map[types.Object]ast.Node{}, bodies: map[any]ast.Node{}, writes: map[ast.Node]atoms{}}
	var files []*ast.File
	for _, n := range names {
		f, err := parser.ParseFile(c.fset, dir+"/"+n, nil, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		files = append(files, f)
	}
	var err error
	conf := types.Config{Sizes: types.SizesFor("gc", arch), Importer: importer.ForCompiler(c.fset, "gc", func(p string) (io.ReadCloser, error) { return os.Open(exports[p]) })}
	if c.pkg, err = conf.Check("fastp", c.fset, files, c.Info); err != nil {
		panic(err)
	}
	file := func(p token.Pos) string { return filepath.Base(c.fset.Position(p).Filename) }
	imported := map[string]bool{}
	for _, p := range c.pkg.Imports() {
		imported[p.Name()] = true
	}
	for p := range exports {
		imported[filepath.Base(p)] = imported[filepath.Base(p)] || !strings.Contains(p, "internal")
	}
	for id, o := range c.Defs {
		if v, ok := o.(*types.Var); o != nil && !(ok && v.IsField()) && o.Parent() != nil &&
			(types.Universe.Lookup(id.Name) != nil || imported[id.Name] && o.Parent() == c.pkg.Scope()) {
			say("name %s %s", file(id.Pos()), id.Name)
		}
	}
	for n, o := range c.Implicits {
		if types.Universe.Lookup(o.Name()) != nil {
			say("name %s %s", file(n.Pos()), o.Name())
		}
	}
	for e, tv := range c.Types {
		if b, ok := tv.Type.Underlying().(*types.Basic); ok && b.Info()&(types.IsFloat|types.IsComplex) != 0 || is[*types.Map](tv.Type) || tv.IsBuiltin() && c.text(e) == "recover" {
			if !tv.IsType() {
				say("form %s %.40s", file(e.Pos()), c.text(e))
			}
		}
	}
	for id, o := range c.Uses {
		if f, _ := o.(*types.Func); o.Pkg() != nil && o.Pkg() != c.pkg && f != nil {
			say("uses %s %s", file(id.Pos()), f.FullName())
		} else if _, imported := o.(*types.PkgName); o.Pkg() != nil && o.Pkg() != c.pkg && !imported {
			say("uses %s %s.%s", file(id.Pos()), o.Pkg().Path(), o.Name())
		}
		if o.Pkg() == c.pkg && common[file(id.Pos())] == 2 && common[file(o.Pos())] != 2 {
			say("build %s %s", file(id.Pos()), id.Name)
		}
	}

	named := map[ast.Node]string{} // each function and literal, with the declaration in which it stands
	for _, f := range files {
		for _, d := range f.Decls {
			name := ""
			switch d := d.(type) {
			case *ast.FuncDecl:
				if name = d.Name.Name; d.Recv != nil {
					t := strings.TrimPrefix(c.text(d.Recv.List[0].Type), "*")
					if name = t + "." + name; common[file(d.Pos())] != 2 && file(c.pkg.Scope().Lookup(t).Pos()) != file(d.Pos()) {
						say("build %s %s", file(d.Pos()), name)
					}
				}
				if d.Body != nil {
					c.bodies[c.Defs[d.Name]], named[d] = d, name
				}
				if !read[name] || d.Body == nil || slices.Contains(pinned, name) {
					say("unread %s func %s %x", file(d.Pos()), name, sha256.Sum256([]byte(c.text(d))))
				}
			case *ast.GenDecl:
				for _, s := range d.Specs {
					if v, ok := s.(*ast.ValueSpec); ok && d.Tok == token.CONST {
						say("unread %s const %s %x", file(d.Pos()), v.Names[0].Name, sha256.Sum256([]byte(c.text(d))))
					} else if ok {
						say("unread %s var %s %x", file(d.Pos()), v.Names[0].Name, sha256.Sum256([]byte(c.text(v))))
						name = "var " + v.Names[0].Name
						named[v] = name
					}
				}
			}
			calls := map[ast.Expr]bool{}
			ast.Inspect(d, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.CallExpr:
					calls[ast.Unparen(n.Fun)] = true
				case *ast.SelectorExpr:
					calls[n.Sel] = calls[n]
					if s := c.Selections[n]; s != nil && (s.Kind() == types.MethodExpr || s.Kind() == types.MethodVal && !calls[n] && (s.Obj().Pkg() != c.pkg || is[*types.Interface](s.Obj().(*types.Func).Signature().Recv().Type()))) {
						say("form %s", c.text(n))
					}
				case *ast.FuncType:
					if n.TypeParams != nil {
						say("form %s", c.text(n))
					}
				case *ast.TypeSpec:
					if n.TypeParams != nil {
						say("form %s", c.text(n))
					}
				case *ast.RangeStmt:
					if is[*types.Signature](c.TypeOf(n.X)) {
						say("form range %s", c.text(n.X))
					}
				case *ast.GoStmt, *ast.ChanType, *ast.SelectStmt:
					say("form %s", c.text(n))
				case *ast.FuncLit:
					c.bodies[n], named[n], c.values = n, name+" literal", append(c.values, n)
				case *ast.Ident:
					if f, ok := c.Uses[n].(*types.Func); ok && !calls[n] {
						c.values = append(c.values, f.Origin())
					}
				}
				return true
			})
		}
	}
	for f := range named {
		within(f, func(n ast.Node) {
			if id, ok := n.(*ast.Ident); ok && c.Defs[id] != nil && c.Defs[id].Parent() != c.pkg.Scope() {
				c.home[c.Defs[id]] = f
			}
			if x, root := c.addressed(n); x != nil {
				c.pointed[x] = true
				if root != nil {
					c.pointed[root] = true
				}
			}
		})
	}
	fixed := atoms{}
	for _, t := range constant {
		if c.pkg.Scope().Lookup(t) == nil { // of the other build
			continue
		}
		u := c.pkg.Scope().Lookup(t).Type()
		for i := range u.Underlying().(*types.Struct).NumFields() {
			fixed[fieldOf(u, i).atom] = true
		}
	}
	arches := map[string]int{}
	global := func(v *types.Var) bool { return v != nil && c.home[v] == nil }
	for f, name := range named {
		c.writes[f] = atoms{}
		within(f, func(n ast.Node) {
			var list []ast.Stmt
			switch b := n.(type) {
			case *ast.BlockStmt:
				list = b.List
			case *ast.CaseClause:
				list = b.Body
			}
			for i, s := range list {
				if file(s.Pos()) != "modulus.go" && c.names(s, c.pkg.Scope().Lookup("limbs").Type()) {
					t := fmt.Sprintf("%s: %.120s", name, c.text(s))
					arches[t]++
					say("key %s, %d", t, arches[t])
				}
				if t := c.text(s); strings.Contains(t, ".base") { // base is a sync.OnceValue, so a call can block
					say("uses %s: %.120s", name, t)
				}
				if t := c.text(s); strings.HasPrefix(t, "if spent") || (strings.Contains(t, ".multiple(") || strings.Contains(t, ".secretSum(")) && !strings.Contains(t, "{") {
					say("clears %s: %s", name, t) // who has the scalar cleared, and whose sum is placed
				}
				if t := c.text(s); t == "clearRegisters()" || strings.Contains(t, ".derive(") && !strings.Contains(t, "{") || t == "wipeNear()" || strings.HasSuffix(t, ".drain()") || strings.HasPrefix(t, "drain(") || strings.HasSuffix(t, ".drainMore()") || t == "clear(x[:])" || t == "clear(half[:])" || t == "clear(k[:])" || t == "clear(d[:])" || strings.HasSuffix(t, ".u = words{}") {
					if e, ok := s.(*ast.ExprStmt); ok { // what is called, not how it is spelt
						id, ok := e.X.(*ast.CallExpr).Fun.(*ast.Ident)
						if !ok {
							id = e.X.(*ast.CallExpr).Fun.(*ast.SelectorExpr).Sel
						}
						t = c.Uses[id].String()
					}
					say("clears %s: %s after %s", name, t, c.text(list[max(i-1, 0)]))
				}
			}
			if s, ok := n.(*ast.IfStmt); ok && strings.Contains(c.text(s.Cond), "GOARCH") {
				say("uses %s: if %s", name, c.text(s.Cond))
			} else if id, ok := n.(*ast.Ident); ok && id.Name == "GOARCH" {
				arches[name]++
				say("uses %s: GOARCH, %d", name, arches[name])
			}
			if call, ok := n.(*ast.CallExpr); ok && c.Types[call.Fun].IsBuiltin() && slices.Contains([]string{"copy", "clear", "append", "delete"}, c.text(call.Fun)) && c.inside(call.Args[0], fixed) {
				say("store %s: %.60s", name, c.text(call))
			}
			for _, l := range targets(n) {
				x, root := c.place(l)
				if root != nil && c.home[root] != f {
					c.shared[root] = true
				}
				if x != nil && (global(root) || (root == nil || c.home[root] != f) && (c.named(x, c.TypeOf(l)).meets(fixed) || c.inside(l, fixed))) && c.text(l) != "_" {
					say("store %s: %s", name, c.text(l))
				}
			}
			if x, root := c.addressed(n); global(root) || x != nil && (fixed[x] || c.inside(n.(ast.Expr), fixed)) && root == nil && !read[strings.TrimSuffix(name, " literal")] {
				say("store %s: address in %s", name, c.text(n))
			}
		})
	}
	for again := true; again; {
		again = false
		for f := range named {
			before := len(c.writes[f])
			within(f, func(n ast.Node) {
				for _, l := range targets(n) {
					if _, root := c.place(l); root == nil || c.home[root] != f {
						c.writes[f].add(c.memory(l))
					}
				}
				if call, ok := n.(*ast.CallExpr); ok {
					c.writes[f].add(c.effect(call))
				}
			})
			again = again || len(c.writes[f]) != before
		}
	}
	for f, name := range named {
		within(f, func(n ast.Node) {
			switch n := n.(type) {
			case *ast.AssignStmt:
				parts := slices.Clone(n.Rhs)
				for _, l := range n.Lhs { // only what leads to the place is evaluated with the right side
					if n.Tok == token.ASSIGN || n.Tok == token.DEFINE {
						l = &ast.UnaryExpr{Op: token.AND, X: l}
					}
					parts = append(parts, l)
				}
				c.side(n, name, false, parts...)
			case *ast.RangeStmt:
				c.operand(n.X, name, true)
				var parts []ast.Expr
				for _, l := range targets(n) {
					parts = append(parts, &ast.UnaryExpr{Op: token.AND, X: l})
				}
				c.side(n.X, name, false, parts...)
			case *ast.ReturnStmt:
				c.side(n, name, false, n.Results...)
			case *ast.ValueSpec:
				c.side(n, name, false, n.Values...)
			case *ast.ExprStmt, *ast.IncDecStmt, *ast.IfStmt, *ast.ForStmt, *ast.SwitchStmt, *ast.CaseClause, *ast.DeferStmt, *ast.GoStmt, *ast.SendStmt, *ast.TypeSwitchStmt:
				for child := range ast.Preorder(n) { // the expressions directly below the statement
					if e, ok := child.(ast.Expr); ok && slices.Contains(heads(n), e) {
						c.operand(e, name, true)
					}
				}
			}
		})
	}
}

func heads(n ast.Node) []ast.Expr {
	switch n := n.(type) {
	case *ast.ExprStmt:
		return []ast.Expr{n.X}
	case *ast.IncDecStmt:
		return []ast.Expr{n.X}
	case *ast.IfStmt:
		return []ast.Expr{n.Cond}
	case *ast.ForStmt:
		return []ast.Expr{n.Cond}
	case *ast.SwitchStmt:
		return []ast.Expr{n.Tag}
	case *ast.CaseClause:
		return n.List
	case *ast.DeferStmt:
		return []ast.Expr{n.Call}
	case *ast.GoStmt:
		return []ast.Expr{n.Call}
	case *ast.SendStmt:
		return []ast.Expr{n.Chan, n.Value}
	}
	return nil
}

// names tells whether s, but for the blocks in it, has an expression that holds a t or points to one. Pointers to structures and moduli do not count.
func (c *checker) names(s ast.Stmt, t types.Type) (found bool) {
	var holds func(types.Type) bool
	holds = func(u types.Type) bool {
		if types.Identical(u, t) {
			return true
		}
		switch v := u.Underlying().(type) {
		case *types.Array:
			return holds(v.Elem())
		case *types.Slice:
			return holds(v.Elem())
		case *types.Pointer:
			_, ok := v.Elem().Underlying().(*types.Struct)
			return !ok && holds(v.Elem())
		case *types.Struct:
			for f := range v.Fields() {
				if n, ok := u.(*types.Named); !(ok && n.Obj().Name() == "modulus") && holds(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	ast.Inspect(s, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && c.TypeOf(e) != nil && holds(c.TypeOf(e)) {
			found = true
		}
		switch n.(type) {
		case *ast.BlockStmt, *ast.CaseClause:
			return false
		}
		return true
	})
	return found
}
