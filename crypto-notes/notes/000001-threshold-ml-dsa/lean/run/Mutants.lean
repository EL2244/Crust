import Lean
open Lean Elab
/-! # The two steps of mutants.py that need Lean

`build FILE MODULE OUT` compiles a file and writes its compiled form to OUT also if proofs fail. Lean then keeps each failed
theorem with `sorry` as its proof, so the files above it can be compiled. Each error is printed with its line.

`walk MODULE THEOREM OLD...` prints the constants of this tree under the theorem, its proof included. With the former compiled files OLD
of the changed modules, it prints `changed C` for each constant C that differs from them, `stale M` for each module M with a constant under
the theorem that rests on a changed one, `failed` for each constant that holds a `sorry` or is an axiom, and `missing` if the theorem is gone. -/

unsafe def build (file module out : String) : IO Unit := do
  enableInitializersExecution
  let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
  let opts := ({} : Options).setBool `autoImplicit false
  let (header, state, log) ← Parser.parseHeader ctx
  let (env, log) ← processHeader header opts log ctx (trustLevel := 1024) (mainModule := module.toName)
  if log.hasErrors then throw (IO.userError (← log.toList[0]!.data.toString))
  let s ← IO.processCommands ctx state (Command.mkState env log opts)
  for m in s.commandState.messages.toList do
    let text := (← m.data.toString).replace "\n" " "
    if m.severity == .error then IO.println s!"error {m.pos.line} {text.take 600}{if text.contains "⊢ False" then " ⊢ False" else ""}"
  writeModule s.commandState.env out

def uses (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    match c with | .inductInfo v => v.ctors.toArray | .ctorInfo v => #[v.induct] | _ => #[]

def walk (module top : Name) (old : List String) : IO Unit := do
  let env ← importModules #[{ module }] {}
  let modules := env.header.moduleNames
  let home (c : Name) := modules[((env.getModuleIdxFor? c).getD default).toNat]!
  let some aim := (env.find? top).filter (!·.type.hasSorry) | return ← IO.println "missing"
  let mut ours : NameSet := {}
  for m in modules do
    if ← (modToFilePath "." m "lean").pathExists then ours := ours.insert m
  -- the constants under the theorem, each with those that use it
  let mut users : Std.HashMap Name (List Name) := {(top, [])}
  let mut stack := #[top]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    for d in uses (env.find? c).get! do
      if d == ``sorryAx || !env.contains d || ours.contains (home d) then
        if !users.contains d && d != ``sorryAx && env.contains d then stack := stack.push d
        users := users.insert d (c :: users.getD d [])
  if old.isEmpty then return ← users.keys.forM IO.println
  let mut differ : NameSet := {}
  for file in old do
    for c in (← readModuleData file).1.constants do
      unless (env.find? c.name).any fun d => d.type == c.type && d.value? true == c.value? true do
        -- a default value of a field is copied where the structure is built, and a recursor shows a change of constructors
        differ := differ.insert <| match c.name with
          | .str (.str s _) "_default" => s ++ `mk
          | .str s "rec" => s
          | n => n
  for c in differ do IO.println s!"changed {c}"
  let mut stale : NameSet := {}
  -- Lean derives lemmas on a definition where they are first needed, and two forms of one lemma cannot be loaded together
  for x in modules, data in env.header.moduleData do
    if ours.contains x && data.constNames.any fun c => differ.contains c.getPrefix && (declRangeExt.find? env c).isNone then
      stale := stale.insert x
  let mut seen := differ
  stack := differ.toArray
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    for u in users.getD c [] do
      unless seen.contains u do
        seen := seen.insert u; stack := stack.push u; stale := stale.insert (home u)
  for x in modules do
    if stale.contains x then IO.println s!"stale {x}"
  let axioms := users.toList.filterMap fun (c, _) => if env.find? c matches some (.axiomInfo _) && c != ``sorryAx then some c else none
  for c in (users.getD ``sorryAx [] ++ axioms).eraseDups do
    let v := (env.find? c).get!
    let mut n := c
    while (declRangeExt.find? env n).isNone && !n.isAnonymous do n := n.getPrefix
    if n.isAnonymous then n := c
    let r := (declRangeExt.find? env n).map fun r => (r.range.pos.line, r.range.endPos.line)
    let kind := if v.type.hasSorry then "definition" else if v.type == aim.type then "claim" else if (env.find? n).any (·.isTheorem) || v.isAxiom then "lemma" else "definition"
    IO.println s!"failed {n} {home c} {kind} {(r.getD default).1} {(r.getD default).2}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["build", file, module, out] => build file module out
  | "walk" :: module :: top :: old => walk module.toName top.toName old
  | _ => throw (IO.userError "see the head of run/Mutants.lean")
