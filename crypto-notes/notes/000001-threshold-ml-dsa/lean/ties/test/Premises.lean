import Lean
open Lean Meta

/-! # The premises of the ties that speak of calls

Usage, in ties/: lake env lean --run test/Premises.lean MODULE,MODULE,... THEOREM ...

For each theorem the walk starts at its type and follows definitions and structures, with the side of each implication. It
prints one line for each premise that may speak of calls: kinds, name, module, first and last line, and clauses. The kinds are
F (a structure with a field on an outside call), D (a definition on an outside call), M (a proposition on a record of
functions, as the models take their primitives) and C (a premise that names translated functions). The clauses of a structure
are its fields that are propositions. A line of kind U names a claim that takes hypotheses with no name on outside calls, and
gives each hypothesis by the calls in it. An outside call is a field of a class that a translation declares for what it does
not translate. The walk goes by these forms, so a premise of another form can pass unlisted. A further line for each theorem
names the definitions and structures that its conclusion claims, and the last line all those that the walk met as assumed.
code/calc/methods/tie_laws.py runs this program on all lists of theorems and compares the result with its table. -/

def libraries : List String := ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
  "ImportGraph", "LeanSearchClient", "Plausible", "Cli", "Aeneas", "AeneasMeta"]
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with | some i => env.header.moduleNames[i.toNat]! | none => .anonymous
def isLib (env : Environment) (c : Name) : Bool := libraries.contains (moduleOf env c).getRoot.toString
def inRust (env : Environment) (c : Name) (part : Name) : Bool :=
  let m := moduleOf env c; m.getRoot == `Rust && m.components.contains part
def isTranslated (env : Environment) (c : Name) : Bool := inRust env c `Funs || inRust env c `Types
def isClaim (t : Expr) : MetaM Bool := try isProp t catch _ => pure false

structure Found where
  depth : Std.HashMap Name Nat := {}
  seen : Std.HashSet (Name × Bool) := {}
  kinds : Std.HashMap Name (List String) := {}
  unnamed : Std.HashMap Name (List String) := {}
  parts : Std.HashMap Name (List Name) := {}
abbrev M := StateRefT Found MetaM
def lastWord : Name → String
  | .str _ s => s
  | _ => ""

def note (c : Name) (kind : String) : M Unit := modify fun s =>
  let c := if lastWord c == "_f" then c.getPrefix else c  -- the body of a definition by recursion
  let old := s.kinds.getD c []
  if old.contains kind then s else { s with kinds := s.kinds.insert c (kind :: old) }

def notePart (whole part : Name) : M Unit := do
  unless isLib (← getEnv) part do modify fun s => { s with parts := s.parts.insert whole (part :: s.parts.getD whole []) }

/-- A class of outside calls. -/
def outsideClass (env : Environment) (s : Name) : Bool :=
  ((moduleOf env s).getRoot == `Rust && !inRust env s `Funs && !inRust env s `Std &&
    (match env.find? (s ++ `mk) with | some k => k.type.getUsedConstants.contains `Aeneas.Std.Result | none => false)) ||
  (lastWord s == "Ext" && !isLib env s)
def isOutsideField (env : Environment) (c : Name) : Bool :=
  match env.getProjectionFnInfo? c with | some i => outsideClass env i.ctorName.getPrefix | none => false

/-- 0 for an outside call, n for a definition that is no translated function and uses one of depth n - 1, and 9 for none. -/
partial def depthOf (c : Name) (fuel : Nat := 3) : M Nat := do
  let env ← getEnv
  if isOutsideField env c then
    let .defnInfo v ← getConstInfo c | return 9
    let r ← forallTelescope v.type fun _ b => pure b.getAppFn
    if r.isConst && outsideClass env r.constName then return 9 else return 0
  if isLib env c || isTranslated env c || fuel == 0 then return 9
  if let some d := (← get).depth[c]? then return d
  let .defnInfo v ← getConstInfo c | return 9
  if ← forallTelescope v.type fun _ b => pure b.isProp then return 9
  let mut d := 9
  for x in v.value.getUsedConstants do
    if x != c then d := min d ((← depthOf x (fuel - 1)) + 1)
  let d' := if (moduleOf env c).getRoot == `Rust && d == 1 then 0 else d
  if fuel == 3 then modify fun s => { s with depth := s.depth.insert c d' }
  return d'
def outsideCalls (e : Expr) : M (Array Name) := e.getUsedConstants.filterM fun x => return (← depthOf x) ≤ 1
def onOutside (e : Expr) : M Bool := return !(← outsideCalls e).isEmpty

/-- A record whose fields are mostly functions. -/
partial def isRecordOfFunctions (c : Name) (fuel : Nat := 3) : MetaM Bool := do
  let env ← getEnv
  if isLib env c || fuel == 0 || (moduleOf env c).getRoot == `Rust then return false
  let some (.inductInfo v) := env.find? c | return false
  let [k] := v.ctors | return false
  if v.type.getForallBody.isProp then return false
  forallTelescope (← getConstInfo k).type fun xs _ => do
    let mut n := 0; let mut other := 0
    for x in xs[v.numParams:] do
      let t ← inferType x
      if ← isClaim t then continue
      let t' ← (try whnf t catch _ => pure t)
      if t'.isForall then n := n + 1
      else if t.getAppFn.isConst && (← isRecordOfFunctions t.getAppFn.constName (fuel - 1)) then n := n + 1
      else unless t'.isSort do other := other + 1
    return n ≥ 1 && other * 2 ≤ n
def onRecord (ty : Expr) : MetaM Bool := forallTelescope ty fun xs _ => do
  let env ← getEnv; let mut b := false
  for x in xs do
    let h ← forallTelescope (← inferType x) fun _ r => pure r.getAppFn
    if h.isConst && !isLib env h.constName then
      if ← isRecordOfFunctions h.constName then b := true
      else if let some (.inductInfo _) := env.find? h.constName then return false
  return b
def onCode (e : Expr) : MetaM Bool := do
  let env ← getEnv
  e.getUsedConstants.anyM fun x => do
    unless inRust env x `Funs && !inRust env x `Std do return false
    let t := (← getConstInfo x).type
    return t.isForall && t.getForallBody.getAppFn.isConstOf `Aeneas.Std.Result
def isPredicate (a : Expr) : MetaM Bool :=
  try forallTelescopeReducing (← inferType a) fun _ r => pure r.isProp catch _ => pure false

mutual
/-- The first flag is true where the term is claimed, and false where it is assumed. The second is true where a proof of the
owner proves the term, under the hypotheses in front of it. -/
partial def walk (owner : Name) (e : Expr) (claimed : Bool) (part := false) : M Unit := do
  match e with
  | .mdata _ b => walk owner b claimed part
  | .letE n t v b _ => withLetDecl n t v fun x => walk owner (b.instantiate1 x) claimed part
  | .lam n t b i => withLocalDecl n i t fun x => walk owner (b.instantiate1 x) claimed part
  | .forallE n t b i =>
    if ← isClaim t then
      if claimed && !(t.getAppFn.isConst && !isLib (← getEnv) t.getAppFn.constName) then
        let calls := "+".intercalate ((← outsideCalls t).map lastWord |>.qsort (· < ·)).toList.eraseDups
        let old := (← get).unnamed.getD owner []
        unless calls.isEmpty || old.contains calls do modify fun s => { s with unnamed := s.unnamed.insert owner (calls :: old) }
      walk owner t (!claimed)
    else
      let h ← forallTelescope t fun _ r => pure r.getAppFn
      if h.isConst && claimed then given h.constName
    withLocalDecl n i t fun x => walk owner (b.instantiate1 x) claimed part
  | _ =>
    let f := e.getAppFn; let as := e.getAppArgs
    let .const c _ := f | return
    if c == ``Not && as.size == 1 then walk owner as[0]! (!claimed)
    else if c == ``Iff then for a in as do walk owner a true; walk owner a false
    else if c == ``Exists && as.size == 2 then
      if let some h := as[0]!.getAppFn.constName? then
        if !claimed then given h
        if part then notePart owner h
      walk owner as[1]! claimed part
    else
      if part then notePart owner (if c == ``Nonempty then (as[0]?.bind (·.getAppFn.constName?)).getD c else c)
      unless isLib (← getEnv) c do visit c claimed
      for a in as do
        if ← isPredicate a then walk owner a claimed (part && c == ``And)
/-- A structure of data that a claim is given: its fields that are propositions are premises. -/
partial def given (c : Name) : M Unit := do
  let env ← getEnv
  if isLib env c || isTranslated env c || (← get).seen.contains (c, false) then return
  match env.find? c with
  | some (.inductInfo _) => visit c false
  | some (.defnInfo v) =>
    modify fun s => { s with seen := s.seen.insert (c, false) }
    let h ← lambdaTelescope v.value fun _ b => pure b.getAppFn
    if h.isConst then given h.constName
  | _ => pure ()
partial def visit (c : Name) (claimed : Bool) : M Unit := do
  let env ← getEnv
  if isLib env c || isTranslated env c || (← get).seen.contains (c, claimed) then return
  modify fun s => { s with seen := s.seen.insert (c, claimed) }
  match env.find? c with
  | some (.defnInfo v) =>
    unless ← forallTelescope v.type fun _ b => pure b.isProp do return
    if !claimed then
      if ← onOutside v.value then note c "D"
      if ← onRecord v.type then note c "M"
      if ← onCode v.value then note c "C"
    walk c v.value claimed claimed
  | some (.inductInfo v) =>
    if !claimed && v.type.getForallBody.isProp then
      if ← onRecord v.type then note c "M"
    if !claimed && !v.type.getForallBody.isProp then
      if ← isRecordOfFunctions c then
        if ← forallTelescope (← getConstInfo v.ctors.head!).type fun xs _ =>
          xs[v.numParams:].toArray.anyM fun x => do isClaim (← inferType x) then note c "M"
    for k in v.ctors do
      forallTelescope (← getConstInfo k).type fun xs _ => do
        for x in xs[v.numParams:] do
          let t ← inferType x
          if ← isClaim t then
            if !claimed then
              if ← onCode t then note c "C"
              if ← onOutside t then note c "F"
            walk c t claimed claimed
          else if !claimed then
            let h ← forallTelescope t fun _ r => pure r.getAppFn
            if h.isConst then given h.constName
  | _ => pure ()
end

/-- The fields of a structure that are propositions. A field that applies a definition of this tree is followed by its name. -/
def claimFields (c : Name) : MetaM (List String) := do
  let env ← getEnv
  let some (.inductInfo v) := env.find? c | return []
  let [k] := v.ctors | return []
  forallTelescope (← getConstInfo k).type fun xs _ => do
    (← xs[v.numParams:].toArray.toList.filterM fun x => do isClaim (← inferType x)).mapM fun x => do
      let name := (← x.fvarId!.getUserName).eraseMacroScopes.toString
      let h ← forallTelescope (← inferType x) fun _ r => pure r.getAppFn
      return match h.constName? with
        | some d => if isLib env d then name else s!"{name}>{d}"
        | none => name

def main (args : List String) : IO UInt32 := do
  let modules :: theorems := args | return 2
  initSearchPath (← findSysroot)
  let env ← importModules ((modules.splitOn ",").toArray.map fun x => ({ module := x.toName } : Import)) {}
  let act : MetaM Unit := do
    let go : M Unit := do
      for t in theorems do
        let some ci := env.find? t.toName | IO.println s!"MISSING {t}"
        try walk t.toName ci.type true true catch _ => IO.println s!"STOPPED {t}"
    let (_, found) ← go.run {}
    let say (kinds : String) (c : Name) (clauses : List String) : MetaM Unit := do
      let (first, last) := ((← findDeclarationRanges? c).map fun r => (r.range.pos.line, r.range.endPos.line)).getD (0, 0)
      IO.println s!"PREMISE {kinds} {c} {moduleOf env c} {first} {last} {",".intercalate clauses}"
    for (c, kinds) in found.kinds do say (String.join kinds) c (← claimFields c)
    for (c, calls) in found.unnamed do say "U" (if lastWord c == "_f" then c.getPrefix else c) calls
    for t in theorems do
      let mut seen : Std.HashSet Name := {}
      let mut todo := [t.toName]
      while !todo.isEmpty do
        let parts := (found.parts.getD todo.head! []).filter (!seen.contains ·)
        seen := seen.insertMany parts
        todo := parts ++ todo.tail!
      IO.println s!"CLAIMS {t} {" ".intercalate (seen.toList.map toString)}"
    IO.println s!"ASSUMED {" ".intercalate (found.seen.toList.filterMap fun (c, claimed) => if claimed then none else some s!"{c}@{moduleOf env c}")}"
    IO.println "DONE"
  let _ ← act.run'.toIO { fileName := "premises", fileMap := default, maxRecDepth := 100000, maxHeartbeats := 0 } { env }
  return 0
