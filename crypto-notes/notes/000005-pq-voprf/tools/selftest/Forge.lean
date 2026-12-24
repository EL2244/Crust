/- lean --run Forge.lean IN OUT info|name|data: changes the first binder of each theorem, or prints the cached data of its body. -/
import Lean
open Lean

unsafe def main (a : List String) : IO Unit := do
  let (d, _) ← readModuleData a[0]!
  let f : ConstantInfo → IO ConstantInfo
    | .thmInfo t@{ type := .forallE n x b i, .. } => do
      if a[2]! == "data" then IO.println (show UInt64 from b.data)
      return .thmInfo { t with type := .forallE (if a[2]! == "name" then `z else n) x b (if a[2]! == "info" then .implicit else i) }
    | c => pure c
  saveModuleData a[1]! `T { d with constants := ← d.constants.mapM f }
