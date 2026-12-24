/-
export MODULE...: writes, in lean4export's format, the declarations of the modules with all that they depend on.
The exporter is that of Lean 4.35.0; only the choice of declarations is made here.
-/
import LeanExport.Basic
open Lean LeanExport

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {}
  M.run env do
    initState env
    dumpMetadata
    for (m, data) in env.header.moduleNames.zip env.header.moduleData do
      unless mods.contains m do continue
      for ci in data.constants do
        -- The compiler's copies of recursive definitions; no proof can mention them.
        unless ci.isUnsafe || ci.isPartial do dumpConstant ci.name
