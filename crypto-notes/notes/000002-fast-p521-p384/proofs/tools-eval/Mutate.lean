import Lean
/-!
lean --run Mutate.lean MODULE N SEED FILE: writes a module Mutants with N changed copies of compiled evaluations of MODULE, as axioms of
the same form.  In each, one literal (a number, or a digit in a string) is changed in the statement or in a constant under it.
-/
open Lean Meta

/-- The literals, in order; with a position, the term in which that literal is changed. -/
partial def change (at_ : Nat) (r : Nat) (e : Expr) : StateM Nat Expr := do
  let here : StateM Nat Bool := modifyGet fun k => (k == at_, k + 1)
  match e with
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ =>
    if ← here then return e.replace fun x => if x == mkRawNatLit n then some (mkRawNatLit (n ^^^ 1)) else none else return e
  | .lit (.natVal n) => return if ← here then mkRawNatLit (n ^^^ 1) else e
  | .lit (.strVal s) =>
    let digits := s.toList.zipIdx.filter (·.1.isDigit)
    if digits.isEmpty || !(← here) then return e
    let (c, i) := digits[r % digits.length]!
    return mkStrLit (String.ofList (s.toList.set i (Char.ofNat (c.toNat ^^^ 1))))
  | .app f a => return .app (← change at_ r f) (← change at_ r a)
  | .lam n t b i => return .lam n t (← change at_ r b) i
  | .letE n t v b d => return .letE n t (← change at_ r v) (← change at_ r b) d
  | .mdata _ b => change at_ r b
  | e => return e

/-- In a statement, all copies of a number are changed, as the proposition is repeated in the instance that decides it. -/
def everywhere (e e' : Expr) : Expr :=
  let old := e.find? fun x => x.isRawNatLit && (e'.find? (· == mkRawNatLit (x.rawNatLit?.get! ^^^ 1))).isSome && (e.find? (· == mkRawNatLit (x.rawNatLit?.get! ^^^ 1))).isNone
  old.elim e' fun x => e.replace fun y => if y == x then some (mkRawNatLit (x.rawNatLit?.get! ^^^ 1)) else none

def data (c : Name) : MetaM (Option DefinitionVal) := do
  let some (.defnInfo v) := (← getEnv).find? c | return none
  let some m := (← getEnv).getModuleIdxFor? c | return none
  let t ← whnf v.type
  if [`NistP, `Isa].contains (← getEnv).header.moduleNames[m.toNat]!.getRoot && !t.isForall && !t.isSort && v.levelParams.isEmpty && !(← isProp t) && !(← isClass? t).isSome then
    return some v else return none

partial def under (e : Expr) : StateT (Array DefinitionVal × NameSet) MetaM Unit := do
  for c in e.getUsedConstants do
    if (← get).2.contains c then continue
    modify fun (a, s) => (a, s.insert c)
    if let some v ← data c then under v.value; modify fun (a, s) => (a.push v, s)

def mutant (k : Nat) (e : Expr) : MetaM Unit := do
  let (_, defs, _) ← (under e).run (#[], {})
  let sites := (defs.map (·.value)).push e |>.map fun v => ((change (2^64) 0 v).run 0).2
  let some total := some (sites.foldl (· + min · 40) 0) |>.filter (· > 0) | throwError "no literal"
  let mut (r, i) := (← IO.rand 0 (total - 1), 0)
  while r ≥ min sites[i]! 40 do (r, i) := (r - min sites[i]! 40, i + 1)
  let (at_, r') := (← IO.rand 0 (sites[i]! - 1), ← IO.rand 0 (2^30))
  let mut new : NameMap Name := {}
  let rename (new : NameMap Name) (v : Expr) := v.replace fun | .const c _ => (new.find? c).map mkConst | _ => none
  for v in defs, j in 0...* do
    let value := if j == i then ((change at_ r' v.value).run 0).1 else rename new v.value
    if value != v.value then
      let name := v.name ++ .mkSimple s!"changed{k}"
      addAndCompile <| .defnDecl { v with name, value, type := rename new v.type, all := [name] }
      new := new.insert v.name name
  let e' := if i == defs.size then everywhere e ((change at_ r' e).run 0).1 else rename new e
  if e' == e then throwError "no change"
  addDecl <| .axiomDecl { name := .mkSimple s!"m{k}" ++ `_native.control.ax_1, levelParams := [], type := ← mkEq e' (mkConst ``true), isUnsafe := false }
  IO.println s!"MUTANT m{k} {if h : i < defs.size then defs[i].name else `statement} {at_}"

unsafe def main (args : List String) : IO Unit := do
  let [m, n, seed, file] := args | throw (.userError "arguments")
  initSearchPath (← findSysroot); IO.setRandSeed seed.toNat!
  enableInitializersExecution
  let env ← importModules #[{module := m.toName}] {} (loadExts := true)
  let some i := env.getModuleIdx? m.toName | return
  let all := env.header.moduleData[i.toNat]!.constants.filterMap fun
    | .axiomInfo v => if v.levelParams.isEmpty then v.type.eq?.map (·.2.1) else none
    | _ => none
  let go : MetaM Unit := do
    let mut k := 0
    for _ in [:20 * n.toNat!] do
      if k == n.toNat! then break
      let saved ← getEnv
      try mutant k all[← IO.rand 0 (all.size - 1)]!; k := k + 1 catch _ => setEnv saved      -- the change does not fit the types
  let options := ({} : Options) |>.set `Elab.async false |>.set `compiler.postponeCompile false |>.set `maxRecDepth (100000 : Nat)
  let (_, s) ← go.run'.toIO { fileName := "", fileMap := default, options, maxHeartbeats := 0, maxRecDepth := 100000 } { env := env.setMainModule `Mutants }
  writeModule s.env file
