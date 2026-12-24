import Lean4Lean.Replay

/-! This program checks compiled Lean modules again with lean4lean, a second implementation of
Lean's kernel. Each argument is a module name. The constants of each module are added, one
at a time, to the environment of its imports. The program prints these lines:
* `AXIOM NAME SHAPE OWN` for each axiom. SHAPE is `native` for a type `decide p = true`,
  `bool` for another `b = true`, and `other` for any other type. OWN says whether the name
  less its last three components is a constant of the module.
* `BARRED NAME USED` for each constant NAME that names a constant USED of `barred` below.
* `REPLAYED MODULE ...` with counts and the time taken, or `REFUSED MODULE: ...` with the error.
The exit code is 0 if every module was replayed and 1 otherwise. The script second.py decides
which axioms are allowed, and lifts the limit on the stack. The bounds on lean4lean's loops
are a hundred times their defaults or more, because some kernel computations of the proofs
need it. Lean's own kernel has no such bound. -/

open Lean

def barred : List Name := [``sorryAx, ``Lean.ofReduceBool, ``Lean.ofReduceNat,
  ``Lean.trustCompiler, ``Lean.reduceBool, ``Lean.reduceNat]

def fuel : Lean4Lean.FuelConfig :=
  { whnf := 10 ^ 9, whnfEager := 10 ^ 10, lazyDelta := 10 ^ 9, etaExpand := 10 ^ 6,
    recDepth := 10 ^ 7, inductiveFuel := 10 ^ 6 }

/-- The complete compiled data of a module. Its memory is never freed. -/
unsafe def readModule (m : Name) : IO ModuleData := do
  let mut files := #[← findOLean m]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let file := level.adjustFileName files[0]!
    unless ← file.pathExists do break
    files := files.push file
  let some (data, _) := (← readModuleDataParts files).back? | throw (.userError "no data")
  return data

def shape (type : Expr) : String :=
  match type.eq? with
  | some (α, b, t) =>
    if !(α.isConstOf ``Bool && t.isConstOf ``Bool.true) then "other"
    else if b.isAppOf ``Decidable.decide then "native" else "bool"
  | none => "other"

/-- The terms in which a constant can name other constants. -/
def terms : ConstantInfo → List Expr
  | .defnInfo { type, value, .. } | .thmInfo { type, value, .. }
  | .opaqueInfo { type, value, .. } => [type, value]
  | .recInfo v => v.type :: v.rules.map (·.rhs)
  | c => [c.type]

/-- Prints the AXIOM and BARRED lines, and returns the number of constants examined. -/
def report (data : ModuleData) : IO Nat := do
  let own := Std.HashSet.ofArray data.constNames
  let examined := data.constants.filter fun c => !c.isUnsafe && !c.isPartial
  for c in examined do
    if c matches .axiomInfo _ then
      IO.println s!"AXIOM {c.name} {shape c.type} {own.contains c.name.getPrefix.getPrefix.getPrefix}"
    unless barred.contains c.name do
      let used := (terms c).map (·.getUsedConstantsAsSet)
      for b in barred.filter (fun b => used.any (·.contains b)) do IO.println s!"BARRED {c.name} {b}"
  return examined.size

/-- Lean keeps one copy of a theorem that two modules state. It is checked in its own module. -/
def isDuplicate (env : Kernel.Environment) (c : ConstantInfo) : Bool :=
  match c, env.find? c.name with
  | .thmInfo v, some (.thmInfo w) => v.type == w.type && v.levelParams == w.levelParams
  | _, _ => false

unsafe def replayModule (m : Name) : IO Unit := do
  let start ← IO.monoMsNow
  let data ← readModule m
  let n ← report data
  let env := (← importModules data.imports {}).toKernelEnv
  let fresh := data.constants.filter (!isDuplicate env ·)
  let map := fresh.foldl (fun s c => s.insert c.name c) ({} : Std.HashMap Name ConstantInfo)
  let (d, _) ← Lean4Lean.Replay.replay { newConstants := map, fuel := fuel } env
  IO.println s!"REPLAYED {m} {n} of {data.constants.size} constants, {d} declarations added, \
    {data.constants.size - fresh.size} duplicates, {(← IO.monoMsNow) - start} ms"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut code : UInt32 := 0
  for arg in args do
    try replayModule arg.toName catch e =>
      IO.println s!"REFUSED {arg}: {(toString e).take 2000}"
      code := 1
    (← IO.getStdout).flush
  return code
