/-
lean --run References.lean MODULE... -- THEOREM...: fails if a declaration of a module under References depends on an axiom other than
Lean's three, or if any module that they import from outside Lean, Mathlib's packages, Aeneas and lean/ has a hole or an axiom. Prints these
modules. It also refuses a definition outside the namespace References, and one under a THEOREM that could be read as another's.
-/
import Lean
open Lean

/-- Two modules may declare one theorem, and the import keeps one proof: `all` holds each of them. -/
partial def visit (all : NameMap (List ConstantInfo)) (n : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun (seen, found) => (seen.insert n, found)
  for c in all.getD n [] do
    if c matches .axiomInfo _ then modify fun (seen, found) => (seen, found.insert n)
    for m in c.getUsedConstantsAsSet.toList ++ (if let .inductInfo i := c then i.ctors else []) do visit all m

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [mods, pinned] := args.splitOn "--" | return 2
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let known := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli,
    `Aeneas, `AeneasMeta, `Standards, `Forms, `Sylvanite, `Meta]
  let mut all : NameMap (List ConstantInfo) := {}
  for d in env.header.moduleData do for c in d.constants do all := all.insert c.name (c :: all.getD c.name [])
  let mut bad := #[]
  let mut roots := #[]
  let mut others : NameSet := {}  -- the last parts of the names of definitions in lean/Sylvanite and in the outside developments
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Sylvanite || !known.contains m.getRoot && m.getRoot != `References then
      for c in d.constants do if let (.str _ s, false) := (c.name, c matches .thmInfo _) then others := others.insert (.mkSimple s)
    if known.contains m.getRoot then continue
    IO.println m
    for c in d.constants do
      if c matches .axiomInfo _ || c.getUsedConstantsAsSet.contains ``sorryAx then bad := bad.push s!"{m}: {c.name} is an axiom or has a hole"
      if m.getRoot == `References then
        roots := roots.push c.name
        unless c matches .thmInfo _ || c.name.getRoot == `References || c.name.isInternalDetail && (declRangeExt.find? env c.name).isNone do bad := bad.push s!"{m}: {c.name} is outside References"
  for n in pinned do unless env.find? n.toName matches some (.thmInfo _) do bad := bad.push s!"{n} is not a theorem"
  let mut todo := pinned.flatMap fun n => (env.find? n.toName).toList.flatMap (·.type.getUsedConstants.toList)
  let mut seen : NameSet := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || (privateToUserName n).getRoot != `References then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    if c matches .thmInfo _ then continue
    todo := c.getUsedConstantsAsSet.toList ++ todo
    if n.components.any (·.toString.startsWith "_") || n.getString!.startsWith "match_" then continue
    let s := Name.mkSimple n.getString!
    if n.getNumParts != 3 || others.contains s || env.contains s || !(getAliases env s false).isEmpty then bad := bad.push s!"{n}: a definition under a statement needs a name of its own"
  let (_, _, found) := (roots.forM (visit all)).run ({}, {})
  for a in found.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do bad := bad.push s!"References depends on the axiom {a}"
  for b in bad do IO.eprintln b
  return if bad.isEmpty then 0 else 1
