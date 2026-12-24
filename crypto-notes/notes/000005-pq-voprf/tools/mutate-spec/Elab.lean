/-
lean --run Elab.lean compile FILE MODULE OLEAN: compiles one file as Lake does, but writes the .olean even when proofs
fail. Lean stores a failed proof as sorry, so the files that import this one can still be checked.
lean --run Elab.lean graph MODULE...: prints one JSON line for each constant of the modules: name, module, whether it
is a theorem, first and last line, and the project's constants (and sorryAx) in its type and in its value.
compile writes the same lines to OLEAN.json.
lean --run Elab.lean foreign MODULE...: prints "module name" for each lemma such as f.eq_1 that Lean made on demand in
another file than that of f.
lean --run Elab.lean drop MODULE IN OUT NAME...: copies an .olean without the named constants.
-/
import Lean
open Lean Elab

def graph (env : Environment) (m : Name) (cs : Array ConstantInfo) (out : String → IO Unit) : IO Unit := do
  let ourMod := env.header.moduleNames.map ((`Sylvanite).isPrefixOf ·)
  let ours (n : Name) := n == ``sorryAx || match env.getModuleIdxFor? n with
    | some i => ourMod[i]!
    | none => true
  for ci in cs do
    let names (e : Option Expr) : Array String :=
      ((e.map (·.getUsedConstants)).getD #[]).filter ours |>.map toString
    let extra := match ci with
      | .inductInfo i => i.ctors.toArray.map toString
      | _ => #[]
    let r := declRangeExt.find? (level := .server) env ci.name
    out <| Json.compress <| toJson [toJson (toString ci.name), toJson (toString m),
      toJson (ci matches .thmInfo _), toJson (r.map (·.range.pos.line)), toJson (r.map (·.range.endPos.line)),
      toJson (names ci.type ++ extra), toJson (names (ci.value? (allowOpaque := true)))]

/-- Prints the messages as `lean --json` does. -/
def say (log : MessageLog) : IO Unit := do
  for m in log.toList do
    unless m.isSilent do IO.println (← m.toJson).compress

/-- Elaborates the file, prints the messages, and returns the environment in spite of errors, up to 100 of them. -/
def compile (file : String) (module : Name) (opts : Options) : IO (Option Environment) := do
  let opts := internal.cmdlineSnapshots.set (async.setIfNotSet opts true) true
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, parser, log) ← Parser.parseHeader input
  if log.hasErrors then say log; return none
  let (env, log) ← processHeader header opts log input (trustLevel := 1024) (leakEnv := true) (mainModule := module)
  say log
  if log.hasErrors then return none
  -- One command at a time: the part already printed is dropped, and only the last state is asked for.
  let mut command := (← Language.Lean.processCommands input parser (Command.mkState env {} opts)).get
  let mut errors := 0
  repeat
    let reports := (Language.toSnapshotTree { command with nextCmdSnap? := none }).getAll
    let log := reports.foldl (· ++ ·.diagnostics.msgLog) MessageLog.empty
    say log
    errors := errors + log.toList.countP (·.severity matches .error)
    if errors > 100 then return none
    let some next := command.nextCmdSnap? | break
    command := next.get
  let env := command.elabSnap.resultSnap.get.cmdState.env
  Runtime.forget (command, env)
  return env

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  match args with
  | ["compile", file, mod, olean] =>
    let opts : Options := ({} : Options).setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false |>.setBool `linter.all false
    let some env ← compile file mod.toName opts | return 1
    let h ← IO.FS.Handle.mk (olean ++ ".json") .write
    graph env mod.toName (← mkModuleData env).constants h.putStrLn
    h.flush
    writeModule env olean
    return 0
  | "graph" :: mods =>
    let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
    for (m, data) in env.header.moduleNames.zip env.header.moduleData do
      if mods.contains m.toString then graph env m data.constants IO.println
    return 0
  | "foreign" :: mods =>
    let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
    let names := env.header.moduleNames
    for (m, data) in names.zip env.header.moduleData do
      unless (`Sylvanite).isPrefixOf m do continue
      for n in data.constNames do
        if let some i := env.getModuleIdxFor? n.getPrefix then
          if names[i]! != m && isReservedName env n then IO.println s!"{m} {n}"
    return 0
  | "drop" :: mod :: src :: dst :: names =>
    let (data, _) ← readModuleData src
    let keep (n : Name) := !names.contains n.toString
    saveModuleData dst mod.toName
      { data with constNames := data.constNames.filter keep, constants := data.constants.filter (keep ·.name) }
    return 0
  | _ => return 2
