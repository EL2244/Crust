package main

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// elems says what an array or a pointer to one holds, and its length.
func elems(t types.Type) string {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		a := p.Elem().Underlying().(*types.Array)
		if named(p.Elem(), "words") {
			return ".words 9"
		} else if unit(a.Elem()) > 0 && a.Len() != 2 {
			return fmt.Sprint(".cells ", a.Len())
		}
		return fmt.Sprint(".plain ", a.Len())
	}
	return ".plain 0"
}

// local says that the variable ends with its function. A generator does not: it is looked at when all is over.
func local(v *ssa.Alloc) bool {
	z := zero(v.Type().Underlying().(*types.Pointer).Elem())
	tag, ok := structs["generator"]
	return !v.Heap && !(ok && strings.Contains(z, fmt.Sprint(".struct ", tag, " ")))
}

// receives says that each use of v is a call of a method of v, which gets v only once.
func receives(v ssa.Value) bool {
	return !slices.ContainsFunc(*v.Referrers(), func(u ssa.Instruction) bool {
		c, ok := u.(*ssa.Call)
		return !ok || c.Call.StaticCallee() == nil || c.Call.StaticCallee().Signature.Recv() == nil || c.Call.Args[0] != v || slices.Contains(c.Call.Args[1:], v)
	})
}

// decides says that c, if it asks a number of math/big for its sign or length, is the only such call, and that an order with a fixed number takes the answer to a branch.
func decides(c *ssa.Call) bool {
	f := c.Call.StaticCallee()
	if f == nil || f.String() != "(*math/big.Int).Sign" && f.String() != "(*math/big.Int).BitLen" {
		return true
	}
	if asked[f] == nil {
		asked[f] = c
	}
	uses := *c.Referrers()
	b, ok := uses[0].(*ssa.BinOp)
	if asked[f] != c || len(uses) != 1 || !ok || b.X != c || !slices.Contains([]token.Token{token.LSS, token.LEQ, token.GTR, token.GEQ}, b.Op) || len(*b.Referrers()) != 1 {
		return false
	}
	_, branch := (*b.Referrers())[0].(*ssa.If)
	_, fixed := b.Y.(*ssa.Const)
	if load, ok := b.Y.(*ssa.UnOp); ok {
		field, ok := load.X.(*ssa.FieldAddr)
		fixed = ok && named(pointee(field.X.Type()), "curve")
	}
	return branch && fixed
}

var asked = map[*ssa.Function]*ssa.Call{}

// allowed says that the package's code takes from a structure of another package only the curve, and D and the public key to call their methods, copies no limbs and replaces no cells.
func allowed(i ssa.Instruction) bool {
	switch i := i.(type) {
	case *ssa.Call:
		return len(*i.Referrers()) > 0 && decides(i) || len(*i.Referrers()) == 0
	case *ssa.Alloc:
		return !foreign(i.Type())
	case *ssa.Field:
		return !foreign(i.X.Type())
	case *ssa.Index:
		return !foreign(i.X.Type())
	case *ssa.UnOp:
		return i.Op != token.MUL || !foreign(i.X.Type()) && !keyed(i.Type())
	case *ssa.Store:
		return !foreign(i.Addr.Type()) && (unit(i.Val.Type()) > 1 || !strings.Contains(zero(i.Val.Type()), ".room"))
	case *ssa.MakeSlice:
		e := i.Type().Underlying().(*types.Slice).Elem()
		return !foreign(types.NewArray(e, 1)) && (unit(e) > 0 || !strings.Contains(zero(e), ".room"))
	case *ssa.FieldAddr:
		if named(pointee(i.X.Type()), "trioSpace") && pointee(i.X.Type()).Underlying().(*types.Struct).Field(i.Field).Name() == "sve" {
			return false // only the units read it
		} else if named(pointee(i.X.Type()), "planes") && named(pointee(i.Type()), "pace") { // it lies in a pool, and is only read
			for _, use := range *i.Referrers() {
				word, ok := use.(*ssa.FieldAddr)
				if !ok || slices.ContainsFunc(*word.Referrers(), func(u ssa.Instruction) bool { load, ok := u.(*ssa.UnOp); return !ok || load.Op != token.MUL }) {
					return false
				}
			}
		} else if n, ok := pointee(i.X.Type()).(*types.Named); ok && n.Obj().Pkg() != pkg.Pkg {
			field := pointee(i.X.Type()).Underlying().(*types.Struct).Field(i.Field).Name()
			for _, use := range *i.Referrers() {
				_, deeper := use.(*ssa.FieldAddr)
				if load, ok := use.(*ssa.UnOp); !(field == "Curve" && ok && load.Op == token.MUL || field == "D" && strings.HasPrefix(i.Parent().Name(), "NewPrivateKey") && ok && load.Op == token.MUL && receives(load) || field == "PublicKey" && (deeper || receives(i))) {
					return false
				}
			}
		}
	}
	return true
}

// keyed says that a value of the type holds limbs.
func keyed(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Array:
		return named(t, "limbs") || keyed(u.Elem())
	case *types.Struct:
		return slices.ContainsFunc(slices.Collect(u.Fields()), func(f *types.Var) bool { return keyed(f.Type()) })
	}
	return false
}

// cleared says that s is x[:] in clear(x[:]), for words x.
func cleared(s *ssa.Slice) bool {
	c, ok := append(*s.Referrers(), nil)[0].(*ssa.Call)
	if !ok || len(*s.Referrers()) != 1 || s.Low != nil || s.High != nil || s.Max != nil || elems(s.X.Type()) != ".words 9" {
		return false
	}
	b, ok := c.Call.Value.(*ssa.Builtin)
	return ok && b.Name() == "clear"
}

func body(f *ssa.Function) string {
	reg := map[ssa.Value]int{}
	for _, p := range f.Params {
		reg[p] = len(reg)
	}
	for _, p := range f.FreeVars {
		reg[p] = len(reg)
	}
	for _, b := range f.Blocks {
		for _, i := range b.Instrs {
			if v, ok := i.(ssa.Value); ok {
				reg[v] = len(reg)
			}
		}
	}
	var before []string
	o := func(v ssa.Value) string {
		switch v := v.(type) {
		case *ssa.Const:
			return ".c " + constantOf(v)
		case *ssa.Function:
			return fmt.Sprintf(".c (.func %d .done)", function(v))
		case *ssa.Builtin:
			n, old := funcs.of("go:" + v.Name())
			if !old {
				bodies = append(bodies, nil)
			}
			return fmt.Sprintf(".c (.func %d .done)", n)
		case *ssa.Global: // the driver has a constant with the value that the running program has
			the := pkg.Func("the_var_" + v.Name())
			if v.Pkg != pkg || the == nil || !types.Identical(the.Signature.Results().At(0).Type(), v.Type()) {
				return ".c .unknown"
			}
			if _, ok := reg[v]; !ok {
				reg[v] = len(reg)
			}
			before = append(before, fmt.Sprintf(".call %d (.c (.func %d .done)) []", reg[v], function(the)))
		case *ssa.Alloc:
			if local(v) {
				return fmt.Sprintf(".c (.own %d [])", reg[v])
			}
		}
		return fmt.Sprint(".r ", reg[v])
	}
	p := func(v ssa.Value) string { return "(" + o(v) + ")" }
	maybe := func(v ssa.Value) string {
		if v == nil {
			return "none"
		}
		return "(some " + p(v) + ")"
	}
	all := func(l []ssa.Value) string {
		var s []string
		for _, v := range l {
			s = append(s, o(v))
		}
		return list(s)
	}
	edge := func(from *ssa.BasicBlock, k int) string {
		to, moves := from.Succs[k], []string{}
		for _, i := range to.Instrs {
			if φ, ok := i.(*ssa.Phi); ok {
				moves = append(moves, fmt.Sprintf("(%d, %s)", reg[φ], o(φ.Edges[slices.Index(to.Preds, from)])))
			}
		}
		return fmt.Sprint(to.Index, " ", list(moves))
	}
	one := func(i ssa.Instruction) string {
		r := 0
		if v, ok := i.(ssa.Value); ok {
			r = reg[v]
		}
		if !driven(f.Pos()) && !allowed(i) {
			return fmt.Sprintf(".refuse \"keys or cells in %s\"", name(f))
		}
		switch i := i.(type) {
		case *ssa.Alloc:
			z := zero(i.Type().Underlying().(*types.Pointer).Elem())
			if local(i) {
				return fmt.Sprintf(".var %d %s %v", r, z, strings.Contains(z, ".room"))
			}
			return fmt.Sprintf(".new %d %s %v %v", r, z, strings.Contains(z, ".room"), slices.Contains([]string{"complit", "slicelit", "makeslice", "varargs", "new"}, i.Comment))
		case *ssa.Store:
			return fmt.Sprintf(".store %s %s", p(i.Addr), p(i.Val))
		case *ssa.UnOp:
			if c, ok := i.X.(*ssa.Convert); ok && i.Op == token.SUB && width(i.Type()) == 64 && width(c.X.Type()) > 0 {
				return fmt.Sprintf(".negWide %d %s", r, p(c.X))
			} else if i.Op == token.SUB && width(i.Type()) == 64 {
				return fmt.Sprintf(".negWide %d %s", r, p(i.X))
			} else if i.Op == token.MUL && named(i.Type(), "words") && !driven(f.Pos()) {
				return fmt.Sprintf(".load %d %s, .call 100000 (.c (.func %d .done)) [.r %d]", r, p(i.X), function(pkg.Func("held")), r)
			} else if s, ok := map[token.Token]string{token.MUL: "load", token.SUB: "neg", token.NOT: "not"}[i.Op]; ok {
				return fmt.Sprintf(".%s %d %s", s, r, p(i.X))
			}
		case *ssa.BinOp:
			return fmt.Sprintf(".bin %d .%s %d %s %s", r, ops[i.Op], max(width(i.X.Type()), 0), p(i.X), p(i.Y))
		case *ssa.FieldAddr:
			return fmt.Sprintf(".field %d %s %d", r, p(i.X), i.Field)
		case *ssa.Field:
			return fmt.Sprintf(".part %d %s %d", r, p(i.X), i.Field)
		case *ssa.Extract:
			return fmt.Sprintf(".part %d %s %d", r, p(i.Tuple), i.Index)
		case *ssa.IndexAddr:
			if w := width(i.Index.Type()); w > 0 { // an unsigned index, as a number of type int
				return fmt.Sprintf(".convert %d %d 0 %s, .index %d %s (.r %d) %s", r, w, p(i.Index), r, p(i.X), r, elems(i.X.Type()))
			}
			return fmt.Sprintf(".index %d %s %s %s", r, p(i.X), p(i.Index), elems(i.X.Type()))
		case *ssa.Index:
			return fmt.Sprintf(".elem %d %s %s", r, p(i.X), p(i.Index))
		case *ssa.Slice:
			if cleared(i) {
				return "" // see Call
			}
			return fmt.Sprintf(".slice %d %s %s %s %s %s", r, p(i.X), maybe(i.Low), maybe(i.High), maybe(i.Max), elems(i.X.Type()))
		case *ssa.SliceToArrayPointer:
			return fmt.Sprintf(".toArray %d %s %d", r, p(i.X), i.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array).Len())
		case *ssa.MakeSlice:
			if e := i.Type().Underlying().(*types.Slice).Elem(); i.Len == i.Cap && unit(e) > 0 {
				return fmt.Sprintf(".makeCells %d %d %s", r, unit(e), p(i.Len))
			} else if i.Len == i.Cap {
				return fmt.Sprintf(".make %d %s %s", r, zero(e), p(i.Len))
			}
		case *ssa.Convert:
			if u, ok := (*i.Referrers())[0].(*ssa.UnOp); ok && len(*i.Referrers()) == 1 && u.Op == token.SUB && width(i.Type()) == 64 && width(i.X.Type()) > 0 {
				return "" // see negWide
			} else if a, b := width(i.X.Type()), width(i.Type()); a >= 0 && b >= 0 {
				return fmt.Sprintf(".convert %d %d %d %s", r, a, b, p(i.X))
			}
		case *ssa.ChangeType: // of slices and functions only
			if _, pointer := i.Type().Underlying().(*types.Pointer); !pointer && zero(i.Type()) == ".nil" {
				return fmt.Sprintf(".move %d %s", r, p(i.X))
			}
		case *ssa.ChangeInterface:
			return fmt.Sprintf(".move %d %s", r, p(i.X))
		case *ssa.MakeInterface:
			return fmt.Sprintf(".iface %d %d %s", r, dynamic(i.X.Type()), p(i.X))
		case *ssa.TypeAssert:
			t, otherwise := i.AssertedType, "none"
			face, abstract := t.Underlying().(*types.Interface)
			if i.CommaOk {
				otherwise = "(some " + zero(t) + ")"
			}
			implementing["<"+text(t)+">"] = func() (l []string) {
				for n := 1; n < len(dynTypes); n++ {
					if abstract && types.Implements(dynTypes[n], face) || !abstract && types.Identical(dynTypes[n], t) {
						l = append(l, fmt.Sprint(n))
					}
				}
				return l
			}
			implementing["<>"] = func() (l []string) { // what they stand for has other methods
				for n := 1; n < len(dynTypes); n++ {
					if standIn(dynTypes[n]) {
						l = append(l, fmt.Sprint(n))
					}
				}
				return l
			}
			return fmt.Sprintf(".assert %d %s <%s> %s %v %s", r, p(i.X), text(t), map[bool]string{true: "[]", false: "<>"}[driven(f.Pos())], !abstract, otherwise)
		case *ssa.MakeClosure:
			return fmt.Sprintf(".closure %d %d %s", r, function(i.Fn.(*ssa.Function)), all(i.Bindings))
		case *ssa.Call:
			if i.Call.IsInvoke() {
				m, _ := methods.of(i.Call.Method.Id())
				return fmt.Sprintf(".invoke %d %s %d %s", r, p(i.Call.Value), m, all(i.Call.Args))
			} else if s, ok := append(i.Call.Args, nil)[0].(*ssa.Slice); ok && cleared(s) {
				return fmt.Sprintf(".store %s (.c (.const 0))", p(s.X))
			} else if g, ok := i.Call.Value.(*ssa.Function); ok && g == pkg.Func("literal") { // of the driver
				n, _ := new(big.Int).SetString(constant.StringVal(i.Call.Args[0].(*ssa.Const).Value), 16)
				return fmt.Sprintf(".move %d (.c (.const 0x%x))", r, n)
			}
			return fmt.Sprintf(".call %d %s %s", r, p(i.Call.Value), all(i.Call.Args))
		case *ssa.Defer:
			if !i.Call.IsInvoke() && i.DeferStack == nil {
				return fmt.Sprintf(".defer %s %s", p(i.Call.Value), all(i.Call.Args))
			}
		case *ssa.RunDefers:
			return ".runDefers"
		case *ssa.Phi:
			return ""
		case *ssa.Jump:
			return ".jump " + edge(i.Block(), 0)
		case *ssa.If:
			if i.Block().Succs[0] != i.Block().Succs[1] {
				return fmt.Sprintf(".branch %s %s %s", p(i.Cond), edge(i.Block(), 0), edge(i.Block(), 1))
			}
		case *ssa.Panic: // not followed; the statements show that runs do not get here
			if !driven(f.Pos()) {
				return fmt.Sprintf(".call 100000 (.c (.func %d .done)) []", function(pkg.Func("more")))
			}
		case *ssa.Return:
			return ".ret " + all(i.Results)
		}
		return fmt.Sprintf(".refuse \"%T in %s\"", i, name(f))
	}
	var blocks []string
	for _, b := range f.Blocks {
		var l []string
		for _, i := range b.Instrs {
			if s := one(i); s != "" {
				l, before = append(append(l, before...), s), nil
			}
		}
		blocks = append(blocks, "\n  "+list(l))
	}
	if len(reg) >= 100000 {
		panic("registers")
	}
	return list(blocks)
}
