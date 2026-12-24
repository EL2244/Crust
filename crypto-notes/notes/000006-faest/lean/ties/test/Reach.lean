import Verifier
/-! lake env lean test/Reach.lean prints the translated definitions that no case reaches by calls, then the definitions of Aeneas's
library that the translation names, listing for each the integer types it is applied to, in the form of note 000005's models.tested. -/
open Lean Meta

def inModule (env : Environment) (m n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => m.isPrefixOf env.header.moduleNames[i]!

partial def reach (env : Environment) (seen : NameSet) (n : Name) : NameSet :=
  if seen.contains n ∨ !(inModule env `Verifier n ∨ inModule env `FaestRust n) then seen
  else (((env.find? n).bind (·.value?)).elim #[] (·.getUsedConstants)).foldl (reach env) (seen.insert n)

def item (env : Environment) (e : Expr) : Option String := do
  let .const n _ := e.getAppFn | none
  let .defnInfo d ← env.find? n | none
  guard (inModule env `Aeneas n ∧ !d.type.getForallBody.isSort ∧ !n.isInternalDetail ∧ (env.getProjectionFnInfo? n).all (·.fromClass))
  let types := e.getAppArgs.toList.filterMap fun a => match a.constName? with
    | some (.str p s) => if p == `Aeneas.Std.UScalarTy || p == `Aeneas.Std.IScalarTy then some s else none
    | _ => none
  " ".intercalate ((n.replacePrefix `Aeneas.Std .anonymous).toString (escape := false) :: types)

run_meta do
  let env ← getEnv
  let definitions := env.constants.toList.map (·.2) |>.filter fun c => c.isDefinition ∧ (inModule env `FaestRust.Funs c.name ∨ inModule env `FaestRust.FunsExternal c.name)
  let seen := reach env {} `answer
  let items ← IO.mkRef ({} : Std.HashSet String)
  for c in definitions do
    let reserved := c.type.isApp ∧ c.type.appArg!.isConstOf ``Unit -- the empty functions that translate.sh adds
    if !c.name.isInternalDetail ∧ !reserved ∧ !seen.contains c.name then IO.println s!"unreached {c.name}"
    discard <| transform c.value! (pre := fun e => do
      if ← isProof e then return .done e
      if let some s := item env e then items.modify (·.insert s)
      return .continue)
  let items := (← items.get).toArray.qsort (· < ·)
  for s in items do -- the walk also meets a name apart from its types
    unless items.any (·.startsWith (s ++ " ")) do IO.println s!"library {s}"
