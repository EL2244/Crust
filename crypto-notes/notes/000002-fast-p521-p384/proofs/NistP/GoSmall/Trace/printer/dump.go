// dump DIR DRIVER NAME SKIP...: prints the package in DIR, with the file DRIVER added, as the Lean term NAME (Check/Ssa.lean).
// It prints what the entries in DRIVER can reach, but for the bodies of SKIP. What it does not know becomes an instruction that refuses.
package main

import (
	"embed"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
	"golang.org/x/tools/go/types/typeutil"
)

var (
	pkg            *ssa.Package
	funcs, methods = table{}, table{}
	structs, dyns  = table{}, table{"": 0} // type 0 is foreign
	bodies         []*ssa.Function
	fields         []string
	file           string // the driver
	dynTypes       = []types.Type{nil}
)

type table map[string]int

func (t table) of(s string) (n int, old bool) {
	if n, old = t[s]; !old {
		n = len(t)
		t[s] = n
	}
	return n, old
}

func text(t types.Type) string                 { return types.TypeString(types.Unalias(t), types.RelativeTo(pkg.Pkg)) }
func named(t types.Type, names ...string) bool { return slices.Contains(names, text(types.Unalias(t))) }

// width is 0 for int, the bits of an unsigned type, and -1 otherwise.
func width(t types.Type) int {
	if b, ok := t.Underlying().(*types.Basic); ok {
		if w, ok := map[types.BasicKind]int{types.Int: 0, types.Uint8: 8, types.Uint16: 16, types.Uint32: 32, types.Uint64: 64, types.Uint: 64}[b.Kind()]; ok {
			return w
		}
	}
	return -1
}

// unit is the number of cells of an element of a workspace, or 0.
func unit(t types.Type) int64 {
	if named(t, "uint64") {
		return 1
	} else if named(t, "element384", "element521") {
		return t.Underlying().(*types.Array).Len()
	}
	return 0
}

func zero(t types.Type) string {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if w := width(t); w == 0 {
			return "(.int 0)"
		} else if w > 0 {
			return "(.const 0)"
		} else if u.Kind() == types.Bool {
			return "(.bool false)"
		}
	case *types.Pointer, *types.Slice, *types.Signature, *types.Interface:
		return ".nil"
	case *types.Array:
		if named(t, "words") || named(t, "limbs") {
			return "(.const 0)"
		} else if k := unit(u.Elem()); k > 0 && u.Len() != 2 { // two are numbers, as the pads of HMAC
			return fmt.Sprintf("(.room %d %d)", k, u.Len())
		}
		return fmt.Sprintf("(.array (V.rep %s %d))", zero(u.Elem()), u.Len())
	case *types.Struct:
		if named(t, "sync.Once") {
			return "(.bool false)"
		}
		if n, ok := types.Unalias(t).(*types.Named); ok && (n.Obj().Pkg() == pkg.Pkg || named(t, "crypto/ecdsa.PublicKey", "crypto/ecdsa.PrivateKey")) {
			var names, parts []string
			for f := range u.Fields() {
				names, parts = append(names, fmt.Sprintf("%q", f.Name())), append(parts, zero(f.Type()))
			}
			tag, old := structs.of(text(t))
			if !old {
				fields = append(fields, fmt.Sprintf("(%q, %s)", text(t), list(names)))
			}
			return fmt.Sprintf("(.struct %d (V.list %s))", tag, list(parts))
		}
	}
	return ".unknown"
}

// driven says that the driver declares what is at pos.
func driven(pos token.Pos) bool { return pos.IsValid() && pkg.Prog.Fset.File(pos).Name() == file }

// standIn says that t is, or points to, a type of the driver; foreign, what holds a structure of another package.
func standIn(t types.Type) bool {
	n, ok := pointee(t).(*types.Named)
	return ok && driven(n.Obj().Pos())
}
func foreign(t types.Type) bool {
	switch u := pointee(t).Underlying().(type) {
	case *types.Array:
		return foreign(types.NewPointer(u.Elem()))
	case *types.Struct:
		n, ok := pointee(t).(*types.Named)
		return !named(pointee(t), "sync.Once") && (ok && n.Obj().Pkg() != pkg.Pkg || slices.ContainsFunc(slices.Collect(u.Fields()), func(f *types.Var) bool { return foreign(types.NewPointer(f.Type())) }))
	}
	return false
}
func pointee(t types.Type) types.Type {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		return types.Unalias(p.Elem())
	}
	return types.Unalias(t)
}

func list(l []string) string { return "[" + strings.Join(l, ", ") + "]" }

// name is f, T.m, or go: and the full name if it is of another package. Wrappers and function literals have a $.
func name(f *ssa.Function) string {
	if f.Origin() != nil {
		f = f.Origin()
	}
	s := f.RelString(pkg.Pkg)
	if f.Object() != nil && f.Object().Pkg() != pkg.Pkg {
		return "go:" + s
	}
	if m := regexp.MustCompile(`^\(\*?(\w+)\)(.*)`).FindStringSubmatch(s); m != nil {
		if s = m[1] + m[2]; strings.HasPrefix(f.Synthetic, "wrapper") {
			s = f.RelString(pkg.Pkg) + "$wrapper"
		}
	}
	return s
}

// function gives the number of f, or of the driver's function x_… that stands for it and has its signature.
func function(f *ssa.Function) int {
	s, other := strings.CutPrefix(name(f), "go:")
	own := []string{"systemReader", "xorPad", "generator.nonce", "work.secretSum", "newHash", "wipeSignalStack", "drain", "generator.drainMore", map[string]string{"amd64": "zeroRegistersAmd", "arm64": "zeroRegistersArm"}[os.Getenv("GOARCH")]}
	if g := pkg.Func("x_" + strings.Trim(regexp.MustCompile(`\W+`).ReplaceAllString(regexp.MustCompile(`\[.*\]`).ReplaceAllString(s, ""), "_"), "_")); g != nil && (other || slices.Contains(own, s)) {
		var ps []*types.Var
		if r := f.Signature.Recv(); r != nil {
			ps = append(ps, r)
		}
		ps = slices.AppendSeq(ps, f.Signature.Params().Variables())
		if !types.Identical(g.Signature, types.NewSignatureType(nil, nil, nil, types.NewTuple(ps...), f.Signature.Results(), f.Signature.Variadic())) {
			panic("signature of " + g.Name())
		}
		f = g
	}
	n, old := funcs.of(name(f))
	if !old {
		bodies = append(bodies, f)
	} else if g := bodies[n]; g.Origin() != f.Origin() || g.Origin() == nil && g.String() != f.String() {
		panic("two functions are named " + name(f))
	}
	return n
}

var plain, inits = regexp.MustCompile("^[a-zA-Z0-9]+$"), 0

// start refuses what could run unread when the program starts, but for two functions init, and other texts of the files in pinned than those here.
func start(f *ast.File, info *types.Info) {
	path := pkg.Prog.Fset.File(f.Pos()).Name()
	source, _ := os.ReadFile(path)
	if code := regexp.MustCompile(`(?m)^// .*\n|^\n`).ReplaceAllString(string(source), ""); pinned[filepath.Base(path)] == code {
		return
	} else if pinned[filepath.Base(path)] != "" {
		panic("the text of " + path)
	}
	for _, g := range f.Comments {
		for _, c := range g.List {
			if strings.Contains(c.Text, "go:linkname") {
				panic("linkname in " + path)
			}
		}
	}
	for _, d := range f.Decls { // the pin is set by secretly alone, and the driver is not called
		g, _ := d.(*ast.FuncDecl)
		ast.Inspect(d, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && info.Uses[id] != nil {
				o := info.Uses[id]
				global := o.Pkg() != nil && o.Parent() == o.Pkg().Scope()
				if driven(o.Pos()) || o.Pkg() == types.Unsafe && id.Name != "Sizeof" && id.Name != "Offsetof" || global && slices.Contains(strings.Fields("procPin procUnpin around iscgo signalStack wipeSignalStack drainSlowly system seats"), id.Name) ||
					global && slices.Contains(strings.Fields("pin unpin erasing WithDataIndependentTiming"), id.Name) && (g == nil || g.Recv != nil || g.Name.Name != "secretly") ||
					global && id.Name == "systemReader" && (g == nil || g.Name.Name != "generateKey") {
					panic("use of " + id.Name + " in " + path)
				}
			}
			return true
		})
	}
	for _, i := range f.Imports {
		if i.Name != nil || !slices.Contains(strings.Fields("bytes crypto crypto/ecdh crypto/ecdsa crypto/elliptic crypto/fips140 crypto/rand crypto/sha512 crypto/subtle encoding "+
			"encoding/asn1 encoding/binary errors golang.org/x/sys/cpu hash io math/big math/bits runtime slices strings sync unsafe"), strings.Trim(i.Path.Value, "\"")) {
			panic("import " + i.Path.Value)
		}
	}
	for _, d := range f.Decls {
		if g, ok := d.(*ast.FuncDecl); ok && g.Name.Name == "init" && g.Recv == nil {
			if inits++; inits > 2 {
				panic("init")
			}
		} else if !ok {
			ast.Inspect(d, func(n ast.Node) bool {
				if c, ok := n.(*ast.CallExpr); ok && !info.Types[c.Fun].IsType() && info.Types[c].Value == nil {
					if g := typeutil.StaticCallee(info, c); g == nil || !slices.Contains(strings.Fields("errors.New sync.OnceValue sync.OnceValues crypto/fips140.Enabled"), g.FullName()) {
						panic("initial value in " + path)
					}
				}
				_, literal := n.(*ast.FuncLit)
				return !literal
			})
		}
	}
}

//go:embed *.go.txt
var texts embed.FS

func kept(name string) string { b, _ := texts.ReadFile(name + ".txt"); return string(b) }

var pinned = map[string]string{"pin.go": kept("pin.go"), "signals_linux.go": kept("signals_linux.go"), "reader.go": kept("reader.go"), "frame.go": kept("frame.go"), "frame_amd64.go": kept("frame_amd64.go"), "frame_other.go": kept("frame_other.go"), "standard.go": kept("standard.go"),
	"signals_other.go": "//go:build !(linux && (amd64 || arm64))\npackage fastp\nfunc wipeSignalStack() {}\n"}

// plainDrain reads generator.drain as one call of drain: both routines leave zero in their argument and change nothing else (Asm),
// and the field that chooses between them is public and named nowhere else.
func plainDrain(dir string, overlay map[string][]byte) map[string][]byte {
	for _, c := range [][3]string{{"nonce.go", "\tslowly bool\n", ""}, {"frame_amd64.go", "\tg.slowly = !intel && len(further) == 0\n", ""},
		{"nonce.go", "drain() {\n\tif g.slowly {\n\t\tdrainSlowly(&g.spare)\n\t\tdrainSlowly(&g.spare)\n\t\tdrainSlowly(&g.spare)\n\t\treturn\n\t}\n\tdrain(&g.spare)\n}\n", "drain() { drain(&g.spare) }\n"}} {
		path := filepath.Join(dir, c[0])
		if overlay[path] == nil {
			overlay[path], _ = os.ReadFile(path)
		}
		if strings.Count(string(overlay[path]), c[1]) != 1 {
			panic("the text of " + path)
		}
		overlay[path] = []byte(strings.Replace(string(overlay[path]), c[1], c[2], 1))
	}
	return overlay
}

func main() {
	dir, _ := filepath.Abs(os.Args[1])
	driver, err := os.ReadFile(os.Args[2])
	file = filepath.Join(dir, "zz_driver.go")
	if _, err := os.Stat(file); err == nil {
		panic(file)
	}
	loaded, err2 := packages.Load(&packages.Config{Mode: packages.LoadSyntax, Dir: dir, Overlay: plainDrain(dir, map[string][]byte{file: driver})}, ".")
	if err != nil || err2 != nil || packages.PrintErrors(loaded) > 0 {
		panic(fmt.Sprint(err, err2))
	}
	_, all := ssautil.Packages(loaded, ssa.InstantiateGenerics)
	pkg = all[0]
	pkg.Build()
	for id, o := range loaded[0].TypesInfo.Defs { // names mean one thing, and those with an underscore are the driver's
		t, isType := o.(*types.TypeName)
		f, isFunc := o.(*types.Func)
		if o != nil && loaded[0].Fset.File(id.Pos()).Name() != file && (isType && (o.Parent() != pkg.Pkg.Scope() || t.IsAlias() || !plain.MatchString(id.Name)) || types.Universe.Lookup(id.Name) != nil && o.Parent() == pkg.Pkg.Scope() ||
			isFunc && (!plain.MatchString(id.Name) || strings.HasPrefix(id.Name, "proc") && pkg.Prog.FuncValue(f).Blocks != nil)) {
			panic("declaration of " + id.Name)
		}
	}
	for _, f := range loaded[0].Syntax {
		if !driven(f.Pos()) {
			start(f, loaded[0].TypesInfo)
		}
		for _, d := range f.Decls {
			if d, ok := d.(*ast.FuncDecl); ok && loaded[0].Fset.File(f.Pos()).Name() == file && strings.HasPrefix(d.Name.Name, "main_") {
				function(pkg.Func(d.Name.Name))
			}
		}
	}
	var texts, rows []string
	for i, seen := 0, map[string]bool{}; i < len(bodies); i++ {
		f := bodies[i]
		blocks := "[]"
		if f != nil && f.Origin() == nil && (f.Pkg == pkg || f.Synthetic != "" && f.Pkg == nil) && !slices.Contains(os.Args[4:], name(f)) {
			blocks = body(f)
		}
		texts = append(texts, blocks)
		for more := i == len(bodies)-1; more; more = false { // the methods that calls through interfaces can reach
			for t := 1; t < len(dynTypes); t++ {
				for sel := range pkg.Prog.MethodSets.MethodSet(dynTypes[t]).Methods() {
					if m, ok := methods[sel.Obj().Id()]; ok && !seen[fmt.Sprint(t, m)] {
						seen[fmt.Sprint(t, m)] = true
						rows = append(rows, fmt.Sprintf("(%d, %d, %d)", t, m, function(pkg.Prog.MethodValue(sel))))
					}
				}
			}
		}
	}
	if len(methods) > 64 {
		panic("methods")
	}
	names := make([]string, len(funcs))
	for s, n := range funcs {
		names[n] = s
	}
	var refs []string
	for i, f := range bodies {
		arity := 0
		if f != nil {
			arity = len(f.Params) + len(f.FreeVars)
		}
		t := regexp.MustCompile("<(.*?)>").ReplaceAllStringFunc(texts[i], func(s string) string { return list(implementing[s]()) })
		fmt.Printf("def %s.f%d : Func := ⟨%q, %d, %s⟩\n", os.Args[3], i, names[i], arity, t)
		refs = append(refs, fmt.Sprintf("%s.f%d", os.Args[3], i))
	}
	fmt.Printf("def %s : Package := ⟨%s,\n  %s,\n  %s⟩\n", os.Args[3], list(refs), list(fields), list(rows))
}

// The types that pass an assertion are known at the end.
var implementing = map[string]func() []string{}

func dynamic(t types.Type) int {
	n, old := dyns.of(text(t))
	if !old {
		dynTypes = append(dynTypes, t)
	}
	return n
}

var ops = map[token.Token]string{token.ADD: "add", token.SUB: "sub", token.MUL: "mul", token.QUO: "div", token.REM: "mod", token.AND: "and", token.OR: "or",
	token.XOR: "xor", token.AND_NOT: "andNot", token.SHL: "shl", token.SHR: "shr", token.EQL: "eq", token.NEQ: "ne", token.LSS: "lt", token.LEQ: "le", token.GTR: "gt", token.GEQ: "ge"}

func constantOf(c *ssa.Const) string {
	if w := width(c.Type()); c.Value == nil {
		return zero(c.Type())
	} else if c.Value.Kind() == constant.Bool {
		return fmt.Sprintf("(.bool %v)", c.Value)
	} else if w == 0 {
		return fmt.Sprintf("(.int (%s))", c.Value.ExactString())
	} else if w > 0 {
		return fmt.Sprintf("(.const %s)", c.Value.ExactString())
	}
	return ".unknown"
}
