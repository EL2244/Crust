import Lean
/-! # What the theorems rest on, read from the environment -/
namespace NistP.Small.Aeneas.Audit
open Lean Elab Command

/-- All constants that the roots reach; through proofs only if deep. -/
def reach (env : Environment) (roots : Array Name) (deep := true) : NameSet := Id.run do
  let mut (seen, todo) : NameSet × Array Name := ({}, roots)
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some c := env.find? n then
        todo := todo ++ if !deep && c matches .thmInfo _ then (if roots.contains n then c.type.getUsedConstants else #[]) else c.getUsedConstantsAsSet.toArray
        if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
  return seen

def moduleOf (env : Environment) (n : Name) : Name := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD env.mainModule
def within (l : List Name) (m : Name) : Bool := l.any (·.isPrefixOf m)
def ours : Name → Bool := within [`NistP, `Isa, `Fastp, `Aeneas, `AeneasMeta]

/-- What stays unknown: Fastp/FunsExternal.lean, the formatter of messages, the width of usize, and a primitive of Lean's strings. -/
def unknown : List Name := [`arch.assembly.machine, `arch.offered, `arch.reported, `arch.mode, `arch.code, `system.line, `Aeneas.Std.core.fmt.Formatter, `System.Platform.getNumBits, `String.Internal.append]
/-- Those of irreducible_def in the libraries, whose type fixes their value. -/
def sealed (env : Environment) (c : ConstantInfo) : Bool := within [`Aeneas.Std.Scalar.Core, `Mathlib] (moduleOf env c.name) && c.type.isAppOfArity ``Subtype 2 && c.type.appArg!.isAppOfArity ``Eq 2
/-- Other code for the compiler, which only evaluation runs: terms written out, and faster twins. -/
def twin (env : Environment) (n : Name) : Bool :=
  Compiler.getImplementedBy? env n == some (n ++ `search) || within [`NistP.Small.X86, `Isa.Sym.Trie, `Aeneas.Data.ListN] n

def listing (env : Environment) (l : Array Name) (each : Array Name → String) : MessageData :=
  let t := l.foldl (init := ({} : NameMap (Array Name))) fun t n => t.insert (moduleOf env n) (((t.find? (moduleOf env n)).getD #[]).push n)
  MessageData.joinSep ((t.toList.toArray.qsort (·.1.lt ·.1)).toList.map fun (m, l) => m!"{m}: {each (l.qsort Name.lt)}") "\n"

/-- `#audit results but modules`: all modules but these are imported; `called.txt` lists the names of the library that the statements and the translated functions under them reach. -/
elab "#audit " "[" results:ident,* "]" &"but" "[" left:ident,* "]" : command => do
  let env ← getEnv
  let mut bad := #[]
  let dir : System.FilePath := "NistP" / "Small" / "Aeneas"
  let files := (← dir.walkDir).filter (·.extension == some "lean")
  if files.isEmpty then bad := bad.push m!"no modules found"
  for f in files do
    let m := (f.withExtension "").components.foldl Name.mkStr .anonymous
    unless m == env.mainModule || env.header.moduleNames.contains m || left.getElems.any (`NistP.Small.Aeneas ++ ·.getId == m) do bad := bad.push m!"not imported: {m}"
  let results ← results.getElems.mapM fun r => liftCoreM (realizeGlobalConstNoOverloadWithInfo r)
  let said := (reach env results false).toArray.qsort Name.lt
  let called := String.join ((said.filter fun n => within [`Aeneas] (moduleOf env n) && !n.isInternalDetail).toList.map (s!"{·}\n"))
  unless called == (← IO.FS.readFile (dir / "Audit" / "called.txt")) do
    IO.FS.writeFile ".lake/called.txt" called
    bad := bad.push m!"the names of the library under the statements are not those of Audit/called.txt (now: .lake/called.txt)"
  let under (p : Name) := env.constants.fold (init := #[]) fun l n _ => if p.isPrefixOf (moduleOf env n) then l.push n else l
  let theorems := (under `NistP.Small.Aeneas).filter fun n => (env.find? n).any (· matches .thmInfo _)
  let csimp := (Compiler.CSimp.ext.getState env).map.toList.map (·.1)
  for n in reach env (theorems ++ (under `Fastp).filter fun n => (env.find? n).any fun c => !c.isUnsafe && !c.isPartial) do
    let some c := env.find? n | continue
    if c matches .axiomInfo _ && !List.contains [``propext, ``Classical.choice, ``Quot.sound] n then bad := bad.push m!"axiom {n}"
    if c matches .opaqueInfo _ && !unknown.contains n && !sealed env c && (said.contains n || ours (moduleOf env n)) then bad := bad.push m!"opaque {n}"
    if !ours (moduleOf env n) then continue
    if c.isUnsafe || c.isPartial then bad := bad.push m!"unsafe or partial {n}"
    if ((Compiler.getImplementedBy? env n).isSome || isExtern env n || csimp.contains n) && !twin env n then bad := bad.push m!"other code for {n}"
  let models := ((reach env (under `Fastp.Funs)).toArray ++ said).filter fun n => within [`Aeneas, `Fastp.FunsExternal] (moduleOf env n) &&
    !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n && (env.getProjectionFnInfo? n).isNone && (env.find? n).any (· matches .defnInfo _ | .inductInfo _ | .opaqueInfo _)
  let models := (models.foldl NameSet.insert {}).toArray
  logInfo m!"{theorems.size} theorems; the translation and the statements take the library's do elaborator, its notations (#usize, ⦃ ⦄, read_discriminant) and {models.size} definitions:\n{
    listing env models fun l => " ".intercalate (l.toList.map fun n => toString (n.replacePrefix `Aeneas.Std .anonymous))}"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"

end NistP.Small.Aeneas.Audit
