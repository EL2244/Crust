import Lean
/-!
interpret MODULE [I N]: evaluates the compiled evaluations of a module (the I-th of N parts of them) once more, by Lean's interpreter.
interpret --list MODULE..: names them, and the imports.

Each use of native_decide or bv_decide has left an axiom e = true in its module.  This program reads the compiled module,
loads no shared library, compiles e as those tactics do, and has the interpreter run it.  The definitions of the package, of Mathlib
and of Lean's own library are all interpreted, and so are the initializers of the first two; machine code runs only for the initializers
of Lean's library and for names that it marks as extern or initialises.
At the end it prints the files that are mapped as code.
-/
open Lean Meta

/-- The term that an axiom of compiled evaluation declares true; a wider test than `nativeAxiom` of Audit.lean. -/
def evaluated (ci : ConstantInfo) : Option Expr :=
  match ci, ci.name, ci.type.eq? with
  | .axiomInfo _, .str (.str (.str _ "_native") _) _, some (t, l, r) =>
    if t.isConstOf ``Bool && r.isConstOf ``Bool.true then some l else none
  | _, _, _ => none

def define (name : Name) (levelParams : List Name) (type value : Expr) : CoreM Unit :=
  addAndCompile <| .defnDecl { name, levelParams, type, value, hints := .abbrev, safety := .safe }

/-- All evaluations run inside one call of the interpreter, which then evaluates each constant once. -/
unsafe def evaluate (todo : Array (ConstantInfo × Expr)) : CoreM Unit := do
  for (ci, e) in todo do define (ci.name ++ `again) ci.levelParams (mkConst ``Bool) e
  let io := mkApp (mkConst ``IO) (mkConst ``Unit)
  let k ← mkArrow (mkConst ``Unit) io
  define `inside [] (← mkArrow k io) (.lam `k k (.app (.bvar 0) (mkConst ``Unit.unit)) .default)
  let (env, opts) := (← getEnv, ← getOptions)
  let inside ← IO.ofExcept <| env.evalConst ((Unit → IO Unit) → IO Unit) opts `inside
  inside fun _ => for (ci, _) in todo do
    let t ← IO.monoMsNow
    let r ← IO.lazyPure fun _ => env.evalConst Bool opts (ci.name ++ `again)
    IO.println s!"AXIOM {ci.name} {(← IO.monoMsNow) - t} {match r with | .ok b => toString b | .error e => e.replace "\n" " "}"
    (← IO.getStdout).flush

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let "--list" :: ms := args then
    for m in ms do
      let (d, _) ← readModuleData (← findOLean m.toName)
      for i in d.imports do IO.println s!"IMPORT {m} {i.module}"
      for ci in d.constants do
        if (evaluated ci).isSome then IO.println s!"LIST {m} {ci.name}"
    IO.println "END"
    return 0
  let m :: part := args | return 2
  let (i, n) := match part.map String.toNat! with
    | [i, n] => (i - 1, n)
    | _ => (0, 1)
  let t0 ← IO.monoMsNow
  let options := ({} : Options) |>.set `interpreter.prefer_native false |>.set `Elab.async false |>.set `maxRecDepth (100000 : Nat)
    |>.set `compiler.postponeCompile false |>.set `compiler.relaxedMetaCheck true
  enableInitializersExecution
  let env ← importModules #[{module := m.toName}] options (leakEnv := true) (loadExts := true)
  let some k := env.getModuleIdx? m.toName | return 2
  let all := env.header.moduleData[k.toNat]!.constants.filterMap fun ci => (evaluated ci).map (ci, ·)
  IO.println s!"MODULE {m} {all.size} {(← IO.monoMsNow) - t0}"
  let todo := all.zipIdx.filterMap fun (x, j) => if j % n == i then some x else none
  discard <| (evaluate todo).toIO { fileName := "", fileMap := default, options, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  for l in ← IO.FS.lines "/proc/self/maps" do
    if let _ :: perm :: _ :: _ :: _ :: file := l.splitOn " " |>.filter (· != "") then
      if perm.contains 'x' then IO.println s!"CODE {" ".intercalate file}"
  IO.println "END"
  return 0
