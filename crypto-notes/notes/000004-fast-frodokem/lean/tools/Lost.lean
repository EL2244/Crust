import Lean
/-!
lean --run tools/Lost.lean FILE MODULE OLEAN [THEOREM ...], for tools/mutants_code.py of the note.

Compiles FILE and writes OLEAN whatever fails. A line "lost NAME WHY" is a declaration without its
proof. For each THEOREM a line "needs THEOREM NAME ..." has the lost declarations that it rests on.
-/
open Lean Elab Meta

def lost (ci : ConstantInfo) : Bool :=
  ci.isAxiom || ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry)

def holds (e : Expr) : MetaM Bool := do
  return (← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)).isConstOf ``true

def parse (text : String) : TermElabM Expr := do
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term text)
  instantiateMVars (← Term.elabTermAndSynthesize stx none)

/-- The closed symbolic runs that a check of aarch64 has, under at most four definitions. -/
partial def blocks (e : Expr) (depth := 4) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEach fun x => do
    if x.isAppOfArity `FrodoAsm.Arm.Term.block 5 && !x.hasLooseBVars then found.modify (·.push x)
  if !(← found.get).isEmpty || depth = 0 then return ← found.get
  let some e ← unfoldDefinition? e | return #[]
  blocks e.headBeta (depth - 1)

/-- The part of a computed check that fails. -/
def why (type : Expr) : TermElabM String := do
  let some (_, check, _) := type.eq? | return "run"
  if check.hasLooseBVars then return "run"
  if check.isAppOf `FrodoAsm.X86.routine_ok then
    let both := (← unfoldDefinition check).headBeta.getArg! 0
    return if ← holds (both.getArg! 0) then "public" else "model"
  let read ← try parse "fun (p : List (BitVec 32)) (lo hi : Nat) =>
    ((p.drop lo).take (hi - lo)).all fun w => (FrodoAsm.Arm.Term.dec w).isSome" catch _ => return "run"
  let found ← blocks check
  for b in found do
    unless ← holds (mkAppN read b.getAppArgs[2:]) do return "model"
    unless ← holds (← mkAppM ``Option.isSome #[b]) do return "address"
  return if found.isEmpty then "run" else "terms"

/-- The same over the propositions that a declaration leaves without proof. -/
def reason (ci : ConstantInfo) : TermElabM String := do
  let open_ ← IO.mkRef #[ci.type]
  (ci.value? (allowOpaque := true)).forM (·.forEach fun x => do
    if x.isAppOfArity ``sorryAx 2 then open_.modify (·.push (x.getArg! 0).getForallBody))
  return ((← (← open_.get).mapM why).find? (· != "run")).getD "run"

unsafe def main (args : List String) : IO Unit := do
  let file :: module :: olean :: theorems := args | throw (.userError "arguments")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, state, messages) ← Parser.parseHeader input
  let options := ({} : Options).setBool `autoImplicit false
  let (env, messages) ← processHeader header options messages input (mainModule := module.toName)
  let done ← IO.processCommands input state (Command.mkState env messages options)
  let env := done.commandState.env
  for m in done.commandState.messages.toList do
    if m.severity == .error then
      IO.println s!"error {file}:{m.pos.line} {((← m.data.toString).replace "\n" " ").take 100}"
  writeModule env olean
  let context := { fileName := file, fileMap := input.fileMap, maxRecDepth := 100000, maxHeartbeats := 0 }
  let line (n : Name) := (declRangeExt.find? env n).elim 0 (·.range.pos.line)
  let here := env.constants.map₂.toList.filter (lost ·.2)
  for (n, ci) in here.mergeSort (line ·.1 ≤ line ·.1) do
    let said ← try (·.1) <$> ((reason ci).run'.run').toIO context { env } catch _ => pure "run"
    IO.println s!"lost {privateToUserName n} {said}"
  let ours (n : Name) := (env.getModuleIdxFor? n).all fun i =>
    [`Proof, `Gen, `Spec].contains env.header.moduleNames[i.toNat]!.getRoot
  for name in theorems do
    let mut todo := #[name.toName]
    let mut seen : NameSet := {}
    let mut found := #[]
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n || !ours n then continue
      seen := seen.insert n
      let some ci := env.find? n | found := found.push n; continue
      if lost ci then found := found.push (privateToUserName n)
      todo := todo ++ ci.getUsedConstantsAsSet.toArray
    IO.println s!"needs {name} {" ".intercalate (found.toList.map toString)}"
