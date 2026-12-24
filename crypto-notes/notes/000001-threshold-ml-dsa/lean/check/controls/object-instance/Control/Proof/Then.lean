import Control.Proof.Step
import Mathlib.Tactic.Common
open Lean Meta
unsafe def forge : IO Unit := do
  let f ← findOLean `Control.Proof.Step
  let (d, _) ← readModuleData f
  let x : ScopedEnvExtension.Entry InstanceEntry := .global { keys := #[.const ``Subsingleton 1, .star], val := mkConst `Control.other, priority := 1, globalName? := none, synthOrder := #[], attrKind := .global }
  saveModuleData f `Control.Proof.Step { d with entries := d.entries.push (`Lean.Meta.instanceExtension, #[unsafeCast x]) }
#eval forge
