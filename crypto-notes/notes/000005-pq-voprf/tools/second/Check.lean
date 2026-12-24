/-
lean --run Check.lean MODULE...: each function and constant of the Gen modules named, formatting apart, has a claim in a module
Claims.*, which does not import the tactic, and a theorem of that type from the usual axioms. Prints what is missing.
-/
import Lean
open Lean

partial def axioms (env : Environment) (n : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  let some ci := env.find? n | return
  if ci matches .axiomInfo _ then modify fun (s, a) => (s, a.insert n)
  for m in ci.getUsedConstantsAsSet.toList ++ (match ci with | .inductInfo i => i.ctors | _ => []) do axioms env m

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {}
  let mut (bad, count) := (0, 0)
  let mut seen : NameSet := {}
  let mut st : NameSet × NameSet := ({}, {})
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Claims).isPrefixOf m && data.imports.any fun i => !([`Init, `Second.Ref, `Second.Elab].contains i.module || (`Sylvanite.Gen).isPrefixOf i.module) then
      IO.println s!"{m} imports more than it may"; bad := bad + 1
    for ci in data.constants do
      if [`Second, `Claims, `Proofs].contains m.getRoot && !ci.name.isInternal then
        if seen.contains ci.name then IO.println s!"{ci.name} is declared twice"; bad := bad + 1
        seen := seen.insert ci.name
        if ci matches .thmInfo _ then st := ((axioms env ci.name).run st).2
      else if [`Second, `Twin, `Claim, `Agrees].contains ci.name.getRoot && ![`Second, `Claims, `Proofs].contains m.getRoot then
        IO.println s!"{m}: {ci.name} hides a name that the claims use"; bad := bad + 1
      unless (`Sylvanite.Gen).isPrefixOf m && args.contains m.toString do continue
      let (.defnInfo _, some doc) := (ci, ← findSimpleDocString? env ci.name) | continue
      if ci.type.getForallBody.isSort || ["Trait implementation", "]: loop", "{impl core::fmt::"].any fun s => (doc.splitOn s).length > 1 then continue
      let (c, t) := (Name.str `Claim (ci.name.toString (escape := false)), Name.str `Agrees (ci.name.toString (escape := false)))
      let home := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!.getRoot)
      if home == some `Claims && (env.find? t matches some (.thmInfo _)) && (env.find? t).get!.type == mkConst c then
        count := count + 1; st := ((axioms env t).run st).2
      else IO.println s!"{ci.name} is not covered"; bad := bad + 1
  let extra := st.2.toList.filter (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do IO.println s!"axioms: {extra}"; bad := bad + 1
  IO.println s!"second: {count} functions and constants agree"
  return if bad == 0 then 0 else 1
