import Lean
import MoulinProg.Keep
/-! Prints the program under the theorem. The program is read from the objects by reduction in the kernel, so compiled code of
the program and of the linker plays no part; only the printers run. Arguments: prefix of the names or "-", program, linker or "-", folder,
further entries and tables of numbers to show (with commas, or "-"), modules. -/
open Lean (Name Environment Kernel.whnf mkConst mkApp)
open Threshold.Lang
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
/-- Names serve the printers only. -/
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
def dom := enum ``Threshold.Dom [("shake256", Threshold.Dom.shake256), ("shake128", .shake128), ("cshake", .cshake)]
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
    | ("commit", [y, z, b]) => pure (.commit (← slice y) (← slice z) (← nat b))
    | ("reply", [y, z]) => pure (.reply (← slice y) (← slice z))
    | ("stop", []) => pure .stop
    | _ => bad "statement" e
  modify fun s => { s with stmts := s.stmts.insert e c }
  pure c
def proc (e : T) : D Proc := do
  let ("mk", [h, b, r]) ← ctor ``Proc e | bad "procedure" e
  pure ⟨← head h, ← stmt b, ← expr r⟩

/-- Numbers, lists and structures of them, as nested lists. -/
partial def numbers (e : T) : D String := do
  let e ← whnf e
  if let .lit (.natVal n) := e then return toString n
  let some (.ctorInfo c) := e.getAppFn.constName?.bind (← read).find? | bad "table" e
  if c.induct == ``Nat then toString <$> nat e
  else toString <$> if c.induct == ``List then list numbers e else do (← ctor c.induct e).2.mapM numbers

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let pre :: program :: link :: dir :: more :: tables :: tops := args | return 2
  let env ← Lean.importModules (tops.toArray.map fun m => {module := m.toName}) {} (loadExts := false)
  let some (.forallE _ (.const ty []) _ _) := ((env.find? program.toName).map (·.type) : Option T) | return 2
  let some (.inductInfo entry) := env.find? ty | return 2
  let linked (e : T) := proc (if link == "-" then e else mkApp (mkConst link.toName) e)
  let go : D (List Proc) := entry.ctors.mapM fun c => do
    let p ← linked (mkApp (mkConst program.toName) (mkConst c))
    unless (if pre == "-" then [c.getString!] else [pre ++ c.getString!, pre ++ c.getString! ++ "e"]).contains p.head.name do throw (.userError s!"the program of {c} is named {p.head.name}")
    pure p
  let rest : D (List Proc) := (if more == "-" then [] else more.splitOn ",").mapM fun n => linked (mkConst n.toName)
  for n in if tables == "-" then [] else tables.splitOn "," do
    IO.println s!"{n} {← ((numbers (mkConst n.toName)).run env).run' {}}"
  Keep.main (← ((do pure ((← go) ++ (← rest)) : D _).run env).run' {}) ["write", dir]
