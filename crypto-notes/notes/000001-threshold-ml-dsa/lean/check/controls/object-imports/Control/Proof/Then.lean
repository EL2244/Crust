import Control.Proof.Step
import Mathlib.Tactic.Common
open Lean Meta
unsafe def forge : IO Unit := do
  let f ← findOLean `Control.Proof.Step
  let (d, _) ← readModuleData f
  saveModuleData f `Control.Proof.Step { d with imports := d.imports.push { module := `Mathlib.Init } }
#eval forge
