import Lean
open Lean

/-! # The translated items that statements reach

Usage, in lean/ties: `lake env lean --run ../../code/tools/Reached.lean Module theorem ...`

The walk starts at the type of each theorem. It follows types, bodies and constructors inside Rust/ and Refine/, and stops at
theorems. It prints each constant of Rust/ that it meets, and then DONE. -/

def main (args : List String) : IO UInt32 := do
  let m :: tops := args | do IO.eprintln "usage: Reached.lean Module theorem ..."; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := m.toName }] {}
  let mut todo : Array Name := #[]
  for t in tops do
    let some c := env.find? t.toName | do IO.eprintln s!"no theorem {t}"; return 1
    todo := todo ++ c.type.getUsedConstants
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let some i := env.getModuleIdxFor? n | continue
    let root := env.header.moduleNames[i.toNat]!.getRoot
    unless root == `Rust || root == `Refine do continue
    if c.isTheorem then continue
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? then todo := todo ++ v.getUsedConstants
    if let .inductInfo d := c then todo := todo ++ d.ctors.toArray
    if root == `Rust then IO.println n
  IO.println "DONE"
  return 0
