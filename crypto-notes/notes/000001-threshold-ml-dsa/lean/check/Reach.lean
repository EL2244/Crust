import Lean
open Lean Meta

/-! # What a statement rests on

Usage: `lake env lean --run check/Reach.lean [-v | -t] Module[,Module...] theorem ...`

For each theorem, the walk starts at its type. It follows the type and the body of each definition, and the constructors of each
structure and inductive type. It stops at proofs, which cannot change what a statement means, and at Lean and the libraries. It prints
the files that hold the declarations reached, with the number of lines that these take, doc comments included. These are the lines
that a reader must read to know what the theorem says. With `-v` it also lists the declarations. With `-t` it prints one
line for each theorem, as run/index/claims.tsv holds it: the theorem, its claim, the module of the claim and the number of lines. -/

def libraries : List String := ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
  "ImportGraph", "LeanSearchClient", "Plausible", "Cli", "Aeneas", "AeneasMeta"]

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- A theorem, or a definition whose type is a proposition, is a proof. The constructors of an inductive proposition are not: they
are what the proposition says. -/
def isProofConstant (c : Name) : MetaM Bool := do
  match ← getConstInfo c with
  | .thmInfo _ => return true
  | .ctorInfo _ | .inductInfo _ | .recInfo _ => return false
  | v => isProp v.type

def uses : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.type.getUsedConstants ++ v.all.toArray
  | v => v.type.getUsedConstants

/-- The head of the conclusion, or else the first constant of this development in it, if that is a proposition. -/
def claimOf (type : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let named := fun c => !c.isInternalDetail && !libraries.contains (moduleOf env c).getRoot.toString
  let conclusion := type.getForallBody
  let some c := conclusion.getAppFn.constName?.filter named <|> conclusion.getUsedConstants.find? named | return none
  forallTelescopeReducing (← getConstInfo c).type fun _ result => return if (← whnf result).isProp then some c else none

def report (verbose table : Bool) (top : Name) : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack := (← getConstInfo top).type.getUsedConstants
  let mut lines : Std.HashMap Name (Std.HashSet Nat) := {}
  let mut names : Array (Name × Nat × Name) := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let m := moduleOf env c
    if libraries.contains m.getRoot.toString then continue
    if ← isProofConstant c then continue
    stack := stack ++ uses (← getConstInfo c)
    if let some r ← findDeclarationRanges? c then
      let mut s := lines.getD m {}
      for k in [r.range.pos.line : r.range.endPos.line + 1] do s := s.insert k
      lines := lines.insert m s
      unless c.isInternalDetail do names := names.push (m, r.range.pos.line, c)
  let rows := lines.toArray.qsort fun a b => a.1.toString < b.1.toString
  let total := rows.foldl (fun n r => n + r.2.size) 0
  if table then
    let claim := (← claimOf (← getConstInfo top).type).map fun c => s!"{c}\t{moduleOf env c}"
    return ← IO.println s!"{top}\t{claim.getD "\t"}\t{total}"
  IO.println s!"{top}: {total} lines in {rows.size} files"
  for (m, s) in rows do
    IO.println s!"  {m} {s.size}"
    if verbose then
      for (_, k, c) in (names.filter (·.1 == m)).qsort fun a b => a.2.1 < b.2.1 do IO.println s!"    {k} {c}"

def main (args : List String) : IO UInt32 := do
  let verbose := args.contains "-v"
  let m :: tops := args.filter (· ∉ ["-v", "-t"]) | do IO.eprintln "usage: Reach.lean [-v | -t] Module[,Module...] theorem ..."; return 2
  initSearchPath (← findSysroot)
  let env ← importModules ((m.splitOn ",").toArray.map fun x => ({ module := x.toName } : Import)) {}
  let cx : Core.Context := { fileName := "reach", fileMap := default, maxRecDepth := 100000, maxHeartbeats := 0 }
  let _ ← (tops.forM fun t => report verbose (args.contains "-t") t.toName).run'.toIO cx { env }
  return 0
