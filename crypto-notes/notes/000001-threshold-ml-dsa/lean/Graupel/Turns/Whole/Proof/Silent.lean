import Graupel.Turns.Whole.Proof.QuietSign
import Graupel.Turns.Whole.Proof.TopPlan
/-! Graupel with tokens: the caller of the key-only forger is quiet, and its signatures have at most 55 hints. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two.Whole.Wide
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}

theorem hinted_wide (A : Adversary F Z (Forgery types)) (i) : Leaves Key.Hinted ((toWide F Z C).run A i) := by
  have few (f : Forgery types) : Key.Hinted (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) (fun f _ _ => ?_) i; exact few f
attribute [local irreducible] Leaves LastMessage.Quiet in
theorem silent : Silent := fun E F Z C A =>
  ⟨Tokens.silenced caps 0 engine _ (rosters E Z C) (links F Z C) ((toWide F Z C).run A),
    Tokens.hinted_fresh (E := engine) (Tokens.hinted_caller (rosters E Z C) caps 0 (Tokens.hinted_handed (rosters E Z C) caps
      (links F Z C) (Tokens.hinted_watch (rosters E Z C) caps (hinted_wide A))))⟩
end Graupel.Turns.Whole
