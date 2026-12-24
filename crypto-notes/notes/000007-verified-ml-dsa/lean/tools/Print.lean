import Lean
import Lang.Gen
/-! Print DIR FILE writes the C for the program under the theorems to DIR, and its trees to FILE. The kernel reads the program from the compiled modules, so
compiled code of the program and of the linker plays no part; only the printer runs. -/
open Lean (Name Environment Kernel.whnf mkConst mkApp)
open MlDsa.Lang
abbrev T := Lean.Expr
structure Seen where
  stmts : Std.HashMap T Stmt := {}
  tables : Std.HashMap T Table := {}
  heads : Std.HashMap T Head := {}
abbrev D := ReaderT Environment (StateRefT Seen IO)

def whnf (e : T) : D T := do
  match Kernel.whnf (← read) {} e with
  | .ok r => pure r
  | .error _ => throw (.userError "the kernel gave up")
def bad {α : Type} (what : String) (e : T) : D α := throw (.userError s!"not a {what}: {(toString e).take 300}")
/-- The last part of the name of the constructor of type ty at the head of e, and its arguments. -/
def ctor (ty : Name) (e : T) : D (String × List T) := do
  let e ← whnf e
  let .const n@(.str _ s) _ := e.getAppFn | bad s!"{ty}" e
  let some (.ctorInfo c) := (← read).find? n | bad s!"{ty}" e
  unless c.induct == ty && e.getAppNumArgs == c.numParams + c.numFields do bad s!"{ty}" e
  pure (s, e.getAppArgs.toList.drop c.numParams)
partial def nat (e : T) : D Nat := do
  let e ← whnf e
  if let .lit (.natVal n) := e then return n
  match ← ctor ``Nat e with
  | ("zero", []) => pure 0
  | ("succ", [n]) => (· + 1) <$> nat n
  | _ => bad "number" e
partial def list {α : Type} (f : T → D α) (e : T) (acc : Array α := #[]) : D (List α) := do
  match ← ctor ``List e with
  | ("nil", []) => pure acc.toList
  | ("cons", [a, l]) => list f l (acc.push (← f a))
  | _ => bad "list" e
def opt {α : Type} (f : T → D α) (e : T) : D (Option α) := do
  match ← ctor ``Option e with
  | ("none", []) => pure none
  | ("some", [a]) => some <$> f a
  | _ => bad "option" e
def enum {α : Type} (ty : Name) (all : List (String × α)) (e : T) : D α := do
  let (s, []) ← ctor ty e | bad s!"{ty}" e
  let some a := all.lookup s | bad s!"{ty}" e
  pure a
/-- Names serve the printer only. -/
partial def str (e : T) : D String := do
  if let .lit (.strVal s) := e then return s
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => pure ((← str a) ++ (← str b))
  | (``ToString.toString, #[.const ``Nat _, _, n]) => toString <$> nat n
  | _ => let .lit (.strVal s) ← whnf e | bad "string" e
         pure s
def flag := enum ``Bool [("false", false), ("true", true)]
def width := enum ``W [("u8", W.u8), ("u16", .u16), ("u32", .u32), ("u64", .u64)]
def lab := enum ``Lab [("pub", Lab.pub), ("any", .any), ("sec", .sec)]
def dom := enum ``MlDsa.Dom [("shake256", MlDsa.Dom.shake256), ("shake128", .shake128)]
def op := enum ``Op [("add", Op.add), ("sub", .sub), ("mul", .mul), ("shl", .shl), ("wadd", .wadd), ("wsub", .wsub), ("wmul", .wmul),
  ("wshl", .wshl), ("mulhi", .mulhi), ("and", .and), ("or", .or), ("xor", .xor), ("shr", .shr), ("rotl", .rotl), ("div", .div),
  ("mod", .mod), ("lt", .lt), ("le", .le), ("eq", .eq), ("ne", .ne)]
def table (e : T) : D Table := do
  if let some t := (← get).tables[e]? then return t
  let ("mk", [n, w, d]) ← ctor ``Table e | bad "table" e
  let ("mk", [l]) ← ctor ``Array d | bad "array" d
  let t : Table := ⟨← str n, ← width w, (← list nat l).toArray⟩
  modify fun s => { s with tables := s.tables.insert e t }
  pure t
partial def expr (e : T) : D Expr := do
  match ← ctor ``Expr e with
  | ("lit", [n]) => pure (.lit (← nat n))
  | ("var", [n]) => pure (.var (← nat n))
  | ("len", [n]) => pure (.len (← nat n))
  | ("get", [a, i]) => pure (.get (← nat a) (← expr i))
  | ("tab", [t, i]) => pure (.tab (← table t) (← expr i))
  | ("bin", [o, w, a, b]) => pure (.bin (← op o) (← width w) (← expr a) (← expr b))
  | ("sel", [c, a, b]) => pure (.sel (← expr c) (← expr a) (← expr b))
  | ("low", [w, a]) => pure (.low (← width w) (← expr a))
  | ("fit", [w, a]) => pure (.fit (← width w) (← expr a))
  | _ => bad "term" e
def slice (e : T) : D Slice := do
  let ("mk", [a, o, l]) ← ctor ``Slice e | bad "slice" e
  pure ⟨← nat a, ← expr o, ← expr l⟩
def var (e : T) : D Var := do
  let ("mk", [n, w, l]) ← ctor ``Var e | bad "variable" e
  pure ⟨← str n, ← width w, ← lab l⟩
def arr (e : T) : D Arr := do
  let ("mk", [n, w, l, s, o]) ← ctor ``Arr e | bad "array" e
  pure ⟨← str n, ← width w, ← lab l, ← opt nat s, ← flag o⟩
def head (e : T) : D Head := do
  let e ← whnf e
  if let some h := (← get).heads[e]? then return h
  let ("mk", [n, k, v, p, l]) ← ctor ``Head e | bad "head" e
  let h : Head := ⟨← str n, ← nat k, ← list var v, ← list arr p, ← list arr l⟩
  modify fun s => { s with heads := s.heads.insert e h }
  pure h
partial def stmt (e : T) : D Stmt := do
  let e ← whnf e
  if let some c := (← get).stmts[e]? then return c
  let c : Stmt ← match ← ctor ``Stmt e with
    | ("skip", []) => pure .skip
    | ("seq", [a, b]) => pure (.seq (← stmt a) (← stmt b))
    | ("set", [x, a]) => pure (.set (← nat x) (← expr a))
    | ("put", [a, i, v]) => pure (.put (← nat a) (← expr i) (← expr v))
    | ("ite", [c, a, b]) => pure (.ite (← expr c) (← stmt a) (← stmt b))
    | ("for", [i, lo, hi, b]) => pure (.for (← nat i) (← expr lo) (← expr hi) (← stmt b))
    | ("call", [h, b, r, x, as, ys]) => pure (.call (← head h) (← stmt b) (← expr r) (← opt nat x) (← list expr as) (← list slice ys))
    | ("xof", [d, y, ys]) => pure (.xof (← dom d) (← slice y) (← list slice ys))
    | ("reveal", [x, a]) => pure (.reveal (← nat x) (← expr a))
    | ("reveals", [y, z]) => pure (.reveals (← slice y) (← slice z))
    | ("reply", [y, z]) => pure (.reply (← slice y) (← slice z))
    | ("stop", []) => pure .stop
    | _ => bad "statement" e
  modify fun s => { s with stmts := s.stmts.insert e c }
  pure c
def proc (e : T) : D Proc := do
  let ("mk", [h, b, r]) ← ctor ``Proc e | bad "procedure" e
  pure ⟨← head h, ← stmt b, ← expr r⟩

/-! The trees as JSON for parse.py, without the printer. Objects keep their numbers and lose their names. Tables, helpers and functions
go to the list defs, once each. -/
open Lean (Json toJson)
abbrev J := StateM (Array Json × Std.HashMap String Nat)
def node (k : String) (l : List Json) : Json := .arr (toJson k :: l).toArray
def many (l : List Json) : Json := .arr l.toArray
def define (j : Json) : J Json := modifyGet fun (a, h) =>
  let k := j.compress
  match h[k]? with | some n => (toJson n, a, h) | none => (toJson a.size, a.push j, h.insert k a.size)
def arrays (l : List Arr) : Json := many (l.map fun a => many [toJson s!"u{a.w.bits}", toJson a.size, toJson a.out])
def maybe {α : Type} (o : Option α) (f : α → J Json) : J Json := o.elim (pure .null) f

namespace TreeC
open C
def ty : Ty → Json | .u8 => "u8" | .u16 => "u16" | .int => "int" | .u32 => "u32" | .u64 => "u64" | .u128 => "u128"
def op : B → Json
  | .mul => "mul" | .div => "div" | .mod => "mod" | .add => "add" | .sub => "sub" | .shl => "shl" | .shr => "shr" | .lt => "lt" | .le => "le"
  | .eq => "eq" | .ne => "ne" | .and => "and" | .xor => "xor" | .or => "or" | .land => "land" | .lor => "lor"
/-- The types to which an operator converts operands of types s, t. -/
def sides (o : B) (s t : Ty) : List Json := if [B.shl, .shr, .land, .lor].contains o then [ty s.up, ty t.up] else [ty (s.up.join t.up), ty (s.up.join t.up)]
/-- Kind, type and parts. -/
partial def expr (e : E) : J Json := do
  let n (k : String) (l : List Json) := node k (ty e.ty :: l)
  match e with
  | .lit v => pure (n "lit" [toJson v])
  | .var _ _ x => pure (n "var" [toJson x])
  | .len _ a => pure (n "len" [toJson a])
  | .get _ _ a i => pure (n "get" [toJson a, ← expr i, ty i.ty.up])
  | .tab _ t d i => pure (n "tab" [← define (node "table" [ty t, toJson d]), ← expr i, ty i.ty.up])
  | .cast _ a => pure (n "cast" [← expr a])
  | .not a => pure (n "not" [← expr a])
  | .bin o a b => pure (n "bin" (op o :: sides o a.ty b.ty ++ [← expr a, ← expr b]))
  | .cond c a b => pure (n "cond" [ty c.ty.up, ← expr c, ← expr a, ← expr b])
  | .call f r ps body args =>
    let barrier := if body matches .var .. then toJson f else .null
    pure (n "call" [← define (node "helper" [barrier, ty r, many (ps.map ty), ← expr body]), many (← args.mapM expr)])
def span (y : Span) : J Json := do pure (many [toJson y.a, ← expr y.off, ← expr y.len, toJson y.shown, ty y.off.ty.up])
def obj (x : Obj) : Json := many [ty x.t, toJson x.x, toJson x.new]
def sign (t : Ty) (o : Option B) (e : E) : Json := o.elim .null fun o => many (op o :: sides o t e.ty)
partial def stmt : S → J (List Json)
  | .skip => pure []
  | .ret => pure [node "ret" []]
  | .seq a b => do pure ((← stmt a) ++ (← stmt b))
  | .set x o e => do pure [node "set" [obj x, sign x.t o e, ← expr e]]
  | .put n t a i o e => do pure [node "put" [← expr (.get n t a i), sign t o e, ← expr e]]
  | .ite c a b => do pure [node "if" [← expr c, many (← stmt a), many (← stmt b)]]
  | .for i x lo hi last body => do
    pure [node "for" [toJson x, ← expr lo, ← expr (if last.isSome then hi else .bin .lt (.var i .u64 x) hi), toJson last.isSome, many (← stmt body)]]
  | .call f body res dst args arrs => do
    let d ← define (node "function" [toJson f.io, many (f.ps.map ty), toJson f.only, toJson (arrs.map (·.shown)), arrays f.locals, many (← stmt body),
      ← maybe res fun (t, e) => do pure (many [ty t, ← expr e])])
    pure [node "call" [d, dst.elim .null obj, many (← args.mapM expr), many (← arrs.mapM span)]]
  | .xof .. => pure [node "xof" []]
  | .reveal x e => do pure [node "reveal" [obj x, ← expr e]]
  | .reveals y z => do pure [node "reveals" [← span y, ← span z]]
  | .reply y z => do pure [node "reply" [← span y, ← span z]]
end TreeC

/-- The trees of C.timed. -/
def trees (ps : List Proc) : Json :=
  let entry (p : Proc) : J Json := do
    pure (many [toJson p.head.name, arrays p.head.params, arrays p.head.locals, many (← TreeC.stmt (C.toS p.head [] p.body).1)])
  let (l, defs, _) := (ps.mapM entry).run (#[], {})
  Json.mkObj [("entries", many l), ("defs", .arr defs)]

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let [dir, file] := args | return 2
  let env ← Lean.importModules #[{module := `Solution}] {} (loadExts := false)
  let ps ← ((list proc (mkConst `MlDsa.OnProgram.shipped)).run env).run' {}
  IO.FS.writeFile file (trees ps).compress
  Gen.main ps [] ["write", dir]
