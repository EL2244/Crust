import Lean
/-! # A first look at object files

lean --run Objects.lean JOB, where each line of the file JOB names a module and then the imports of its source. The program reads each
object file as plain data, before the audit or the replay loads it, and refuses four things that Lean does not write for a source that
the lint lets pass: constants listed under other names, imports other than those of the source (a file of the
module system counts as such), an instance that is no named constant,
and a use of the kernel's calls to compiled code. -/
open Lean Meta

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for line in ← IO.FS.lines args.head! do
    let m :: wanted := (line.splitOn " ").map String.toName | continue
    let (d, _) ← readModuleData (← findOLean m)
    let problem (s : String) := IO.println s!"PROBLEM {m} {s}"
    if d.constNames != d.constants.map (·.name) then problem "lists its constants under other names"
    if d.isModule || (d.imports.toList.map (·.module)).filter (· != `Init) != wanted then problem "imports other modules than its source"
    for e in (d.entries.filter (·.1 == `Lean.Meta.instanceExtension)).flatMap (·.2) do
      let x := match (unsafeCast e : ScopedEnvExtension.Entry InstanceEntry) with | .global x => x | .scoped _ x => x
      if x.globalName?.isNone || x.val.constName? != x.globalName? then problem "offers an instance that is no named constant"
    for c in d.constants do
      let used := c.getUsedConstantsAsSet
      if used.contains ``Lean.reduceBool || used.contains ``Lean.reduceNat then problem s!"calls compiled code in {c.name}"
    IO.println s!"SEEN {m}"
