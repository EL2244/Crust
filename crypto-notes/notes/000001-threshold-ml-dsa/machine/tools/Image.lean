import Lean
/-! Shows the binaries under the end theorems. They are taken from the statements and read by reduction in the kernel, so compiled
code plays no part; image.py spells out the parts as unpack does. Arguments: module, then triples: label, theorem "for all i, HoldsAll (B i) code bare F" (labels phase, batch: "Carries (B i) code"; label checks: no entry is bare), and a list (with
commas, or "-") of theorems whose conclusion must name the same B and code. -/
open Lean
def Lean.Expr.instantiateForall' (e : Expr) (xs : Array Expr) : Expr := xs.foldl (fun e x => e.bindingBody!.instantiate1 x) e
abbrev D := ReaderT Environment IO

def whnf (e : Expr) : D Expr := do
  match Kernel.whnf (← read) {} e with
  | .ok r => pure r
  | .error _ => throw (.userError "the kernel gave up")
def bad {α : Type} (what : String) (e : Expr) : D α := throw (.userError s!"not a {what}: {(toString e).take 300}")
def ctor (ty : Name) (e : Expr) : D (String × List Expr) := do
  let e ← whnf e
  let .const n@(.str _ s) _ := e.getAppFn | bad s!"{ty}" e
  let some (.ctorInfo c) := (← read).find? n | bad s!"{ty}" e
  unless c.induct == ty && e.getAppNumArgs == c.numParams + c.numFields do bad s!"{ty}" e
  pure (s, e.getAppArgs.toList.drop c.numParams)
partial def nat (e : Expr) : D Nat := do
  let e ← whnf e
  if let .lit (.natVal n) := e then return n
  match ← ctor ``Nat e with
  | ("zero", []) => pure 0
  | ("succ", [n]) => (· + 1) <$> nat n
  | _ => bad "number" e
partial def list {α : Type} (f : Expr → D α) (e : Expr) (acc : Array α := #[]) : D (Array α) := do
  match ← ctor ``List e with
  | ("nil", []) => pure acc
  | ("cons", [a, l]) => list f l (acc.push (← f a))
  | _ => bad "list" e
def str (e : Expr) : D String := do
  let .lit (.strVal s) ← (if e.isStringLit then pure e else whnf e) | bad "string" e
  pure s
/-- name:written:size, with "-" for any size -/
def param (e : Expr) : D String := do
  let ("mk", [n, w, _, size, out]) ← ctor `Threshold.Lang.Arr e | bad "array" e
  let ("u8", []) ← ctor `Threshold.Lang.W w | bad "width of bytes" w
  let k ← match ← ctor ``Option size with | ("some", [k]) => toString <$> nat k | _ => pure "-"
  pure s!"{← str n}:{(← ctor ``Bool out).1}:{k}"
/-- All values of a finite type whose constructors have at most one field. -/
partial def values (ty : Expr) : D (List Expr) := do
  let ty ← whnf ty
  let .const n ls := ty.getAppFn | bad "type" ty
  let some (.inductInfo info) := (← read).find? n | bad "type" ty
  info.ctors.flatMapM fun c => do
    let some (.ctorInfo v) := (← read).find? c | bad "type" ty
    let f := mkAppN (mkConst c ls) ty.getAppArgs
    match v.numFields, (v.type.instantiateLevelParams v.levelParams ls).instantiateForall' ty.getAppArgs with
    | 0, _ => pure [f]
    | 1, .forallE _ t _ _ => (·.map (mkApp f)) <$> values t
    | _, _ => bad "finite type" ty
def statement (n : String) : D Expr := do
  let some (.thmInfo t) := (← read).find? n.toName | throw (.userError s!"no theorem {n}")
  pure t.type

def shown (label thm others : String) : D Unit := do
  for (i, target) in [(``Bool.false, `Machine.x64), (``Bool.true, `Machine.a64)] do
    let .forallE _ (.const ``Bool []) body _ ← statement thm | throw (.userError s!"{thm}: form")
    let body := body.instantiate1 (mkConst i)
    let (ty, B, code) ← match label, body.getAppFnArgs with
      | "phase", (`Threshold.Processor.Carries, #[ty, B, code]) | "batch", (`Threshold.Processor.Carries, #[ty, B, code]) => pure (ty, B, code)
      | "moulin", (`Threshold.Processor.HoldsAll, #[ty, B, code, .lam _ _ b _, _]) =>
        -- empty stores are asked for make alone, or for the one entry of Unit
        unless ty.isConstOf ``Unit || b == mkApp3 (mkConst ``Eq [.succ .zero]) ty (.bvar 0) (mkConst `Threshold.Moulin.Entry.make) do bad "list of bare entries" b
        pure (ty, B, code)
      | "checks", (`Threshold.Processor.HoldsAll, #[ty, B, code, .lam _ _ (.const ``False []) _, _]) => pure (ty, B, code)
      | _, _ => bad "statement HoldsAll or Carries" body
    for o in if others == "-" then [] else others.splitOn "," do
      let xs := (← statement o).getForallBody.getAppArgs
      unless (xs.toList.zip xs.toList.tail).any (fun (x, y) => mkApp x (mkConst i) == B && y == code) do
        throw (.userError s!"{o} speaks of another binary than {thm}")
    let ("mk", [T, I, entry]) ← ctor `Threshold.Processor.Binary B | bad "binary" B
    unless T == mkConst target do bad s!"target {target}" T
    let ("mk", [bytes, stack, hooks]) ← ctor `Threshold.Processor.Image I | bad "image" I
    let name := s!"{label} {if i == ``Bool.false then "x64" else "a64"}"
    IO.println s!"stack {name} {← nat stack}"
    let hook (h : Expr) : D String := do
      let ("mk", [a, r]) ← ctor ``Prod h | bad "pair" h
      let ("mk", [d, k]) ← ctor ``Prod r | bad "pair" r
      pure s!"{← nat a}:{(← ctor `Threshold.Dom d).1}:{← nat k}"
    IO.println s!"hooks {name} {",".intercalate (← list hook hooks).toList}"
    for e in ← values ty do
      let ("mk", [head, _, _]) ← ctor `Threshold.Lang.Proc (mkApp code e) | bad "procedure" e
      let ("mk", [n, _, _, ps, _]) ← ctor `Threshold.Lang.Head head | bad "head" head
      let ("mk", [a, w]) ← ctor ``Prod (mkApp entry e) | bad "pair" e
      IO.println s!"entry {name} {← str n} {← nat a} {← nat w} {",".intercalate (← list param ps).toList}"
    let (`Threshold.Processor.unpack, #[parts]) := bytes.getAppFnArgs | bad "term unpack parts" bytes
    let part (p : Expr) : D String := do
      let ("mk", [n, v]) ← ctor ``Prod p | bad "pair" p
      pure s!"{← nat n}:{← nat v}"
    IO.println s!"bytes {name} {",".intercalate (← list part parts).toList}"

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let top :: rest := args | return 2
  let env ← importModules #[{module := top.toName}] {} (loadExts := false)
  let rec go : List String → D Unit
    | a :: b :: c :: l => do shown a b c; go l
    | _ => pure ()
  (go rest).run env
  IO.println "end"
  return 0
