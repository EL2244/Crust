import Lean
/-! An equation that holds by evaluation, left to the kernel. -/
open Lean Elab Tactic Meta in
elab "kernel_rfl" : tactic => do
  match_expr ← instantiateMVars (← getMainTarget) with
  | Eq _ left _ => closeMainGoal `kernel_rfl (← mkEqRefl left) (checkUnassigned := false)
  | _ => throwError "the goal is not an equation"
