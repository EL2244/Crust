import Lean
import NistP.Formulas.Run

/-!
# Closing a goal by the kernel's conversion check

Unfolding `Slp.Run` on a long program is instantaneous for the kernel, but takes the elaborator's
unifier exponential time. `kernel_exact e` gives `e` as the proof of the goal and leaves the
comparison of its type with the goal to the kernel, which refuses the theorem if they differ.
Nothing is added to what has to be trusted.
-/
open Lean Elab Tactic in
elab "kernel_exact " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.withSynthesize (elabTermEnsuringType e none)
  g.assign (← instantiateMVars e)
  replaceMainGoal []
