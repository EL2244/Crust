import Lean
/-! Shows the binaries under the theorems: the values of signer, read by the kernel from the compiled modules. build.py spells out the
parts as unpack does. -/
open Lean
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
  let ("mk", [n, w, _, size, out]) ← ctor `MlDsa.Lang.Arr e | bad "array" e
  let ("u8", []) ← ctor `MlDsa.Lang.W w | bad "width of bytes" w
  let k ← match ← ctor ``Option size with | ("some", [k]) => toString <$> nat k | _ => pure "-"
  pure s!"{← str n}:{(← ctor ``Bool out).1}:{k}"
def shown : D Unit := do
  let ty := mkConst `MlDsa.Lang.Proc
  for (i, target) in [(``Bool.false, `Machine.x64), (``Bool.true, `Machine.a64)] do
    let B := mkApp3 (mkConst `MlDsa.Processor.signer) ty (.lam `p ty (.bvar 0) .default) (mkConst i)
    let ("mk", [T, I, entry]) ← ctor `MlDsa.Processor.Binary B | bad "binary" B
    unless T == mkConst target do bad s!"target {target}" T
    let ("mk", [bytes, stack, hooks]) ← ctor `MlDsa.Processor.Image I | bad "image" I
    let name := if i == ``Bool.false then "x64" else "a64"
    IO.println s!"stack {name} {← nat stack}"
    let hook (h : Expr) : D String := do
      let ("mk", [a, r]) ← ctor ``Prod h | bad "pair" h
      let ("mk", [d, k]) ← ctor ``Prod r | bad "pair" r
      pure s!"{← nat a}:{(← ctor `MlDsa.Dom d).1}:{← nat k}"
    IO.println s!"hooks {name} {",".intercalate (← list hook hooks).toList}"
    for e in ← list pure (mkConst `MlDsa.OnProgram.entries) do
      let ("mk", [head, _, _]) ← ctor `MlDsa.Lang.Proc e | bad "procedure" e
      let ("mk", [n, _, _, ps, _]) ← ctor `MlDsa.Lang.Head head | bad "head" head
      let ("mk", [a, w]) ← ctor ``Prod (mkApp entry e) | bad "pair" e
      IO.println s!"entry {name} {← str n} {← nat a} {← nat w} {",".intercalate (← list param ps).toList}"
    let (`MlDsa.Processor.unpack, #[parts]) := bytes.getAppFnArgs | bad "term unpack parts" bytes
    let part (p : Expr) : D String := do
      let ("mk", [n, v]) ← ctor ``Prod p | bad "pair" p
      pure s!"{← nat n}:{← nat v}"
    IO.println s!"bytes {name} {",".intercalate (← list part parts).toList}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  shown.run (← importModules #[{module := `Solution}] {} (loadExts := false))
  IO.println "end"
