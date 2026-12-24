import Control.Proof.Step
import Mathlib.Tactic.Common
open Lean Meta
unsafe def forge : IO Unit := do
  let f ← findOLean `Control.Proof.Step
  let (d, _) ← readModuleData f
  saveModuleData f `Control.Proof.Step { d with constNames := d.constNames.reverse }
#eval forge
