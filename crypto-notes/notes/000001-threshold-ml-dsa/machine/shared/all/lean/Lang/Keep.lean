import Lean.Elab.Tactic.ElabTerm
/-! A small context for the arithmetic. -/
open Lean Elab Tactic in
/-- Drops all hypotheses but the named ones and those that they or the goal mention. -/
elab "keep_only" hs:(ppSpace colGt ident)* : tactic => withMainContext do
  let kept ← getFVarIds hs
  let rest := (← getLCtx).getFVarIds.filter (!kept.contains ·)
  replaceMainGoal [← (← getMainGoal).tryClearMany rest]
