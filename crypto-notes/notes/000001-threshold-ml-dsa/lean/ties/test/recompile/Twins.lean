import Lean
/-! lean --run Twins.lean TOP OUT: Lean compiles a recursive definition f from a twin that no kernel check ties to f. For each f
in OUT/twins.txt, the twin must have f's type, and the kernel must accept that f equals the twin's body, with f in place of the twin, by f's own equation. A partial
definition has no equation, so its name is added to OUT/trusted.txt. Each safe declaration of the modules whose sources lie in OUT/src
must rest on the three standard axioms alone. -/
open Lean Meta Compiler

def check (f : Name) : MetaM Bool := do
  if (← getConstInfo f) matches .opaqueInfo _ then return false
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "{f} has no equation"
  let info ← getConstInfo eqn
  let type ← forallTelescope info.type fun xs eq => do
    let some (_, lhs, _) := eq.eq? | throwError "{eqn} is no equation"
    let .const g levels := lhs.getAppFn | throwError "{eqn} is no equation"
    unless g == f && lhs.getAppArgs == xs do throwError "{eqn} is no equation of {f}"
    let twin ← getConstInfo (mkUnsafeRecName f)
    unless twin.instantiateTypeLevelParams levels == (← inferType lhs.getAppFn) do throwError "its type is another"
    let body := twin.instantiateValueLevelParams! levels |>.replace fun
      | .const n us => (isUnsafeRecName? n).map (.const · us)
      | _ => none
    mkForallFVars xs (← mkEq lhs (mkAppN body xs))
  let name := f ++ `equals_twin
  addDecl (.thmDecl { name, levelParams := info.levelParams, type, value := .const eqn (info.levelParams.map .param) })
  let more := (← collectAxioms name).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless more.isEmpty do throwError "{eqn} rests on {more}"
  return true

unsafe def main (args : List String) : IO UInt32 := do
  let [top, out] := args | return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Replay.Boxes }, { module := top.toName }] {} (loadExts := true)
  let listed ← IO.FS.Handle.mk (out ++ "/trusted.txt") .append
  let context := { fileName := "twins", fileMap := default, options := Elab.async.set {} false, maxHeartbeats := 0 }
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless ← (modToFilePath (out ++ "/src") m "lean").pathExists do continue
    for c in data.constants.filter (!·.isUnsafe) do
      let more := (← (collectAxioms c.name : CoreM _).toIO context { env }).1.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
      unless more.isEmpty do IO.eprintln s!"error: {c.name} in {m} rests on {more}"; return 1
  for f in ← IO.FS.lines (out ++ "/twins.txt") do
    try unless (← (check f.toName).run'.toIO context { env }).1 do listed.putStrLn f
    catch e => IO.eprintln s!"error: the twin of {f} is refused: {e}"; return 1
  return 0
