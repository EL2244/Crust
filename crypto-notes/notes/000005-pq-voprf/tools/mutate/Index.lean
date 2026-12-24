/-
lean --run Index.lean ROOTS MODULE...: prints, as JSON lines, the modules under Sylvanite and then each of their declarations: its lines,
whether the theorems named in the file ROOTS depend on it, and the constants of these modules that its type and value mention.
-/
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let roots :: mods := args | return 2
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let names := env.header.moduleNames
  let modOf (n : Name) := (env.getModuleIdxFor? n).map (names[·]!) |>.getD .anonymous
  let ours (n : Name) := (`Sylvanite).isPrefixOf (modOf n)
  let gen (n : Name) := (`Sylvanite.Gen).isPrefixOf (modOf n)
  let mut todo := (← IO.FS.lines roots).toList.map String.toName
  for r in todo do unless env.contains r do throw (.userError s!"unknown root {r}")
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail
    if seen.contains n || !ours n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let extra := match ci with | .inductInfo i => i.ctors | _ => []
    todo := ci.getUsedConstantsAsSet.toList ++ extra ++ todo
  let strs (s : List Name) := toJson ((s.filter ours).map (·.toString (escape := false)))
  IO.println (Json.mkObj [("modules", toJson (env.header.moduleNames.filter (`Sylvanite).isPrefixOf |>.map toString))]).compress
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Sylvanite).isPrefixOf m do continue
    for ci in data.constants do
      -- An auxiliary declaration has the lines of the declaration that made it.
      let rec lines (n : Name) : Nat → Option (Nat × Nat)
        | 0 => none
        | k + 1 => match declRangeExt.find? (level := .exported) env n with
          | some r => if modOf n == m then some (r.range.pos.line, r.range.endPos.line) else none
          | none => if n.isAnonymous then none else lines n.getPrefix k
      IO.println (Json.mkObj [("name", ci.name.toString (escape := false)), ("module", toString m), ("used", seen.contains ci.name),
        ("thm", (ci matches .thmInfo _ : Bool)), ("gen", gen ci.name), ("lines", toJson (lines ci.name 20)),
        ("type", strs ci.type.getUsedConstants.toList),
        ("value", strs ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList) |>.getD []))]).compress
  return 0
