import Refine.Feed.Proof.Game
import Common.Threshold.Refused.Proof.Bearing
/-! # The same game, for the goal of the model that bears all corrupt parties -/
noncomputable section
namespace Refine.Feed
open Common Common.Threshold Common.Threshold.Refused.Proof
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {c : Code S} {M : Model S} {E : Env O RO}
  {Rel : τ.Id → S.State → c.State → Prop}
theorem unanswered_eqBorn (h : Follows E c Rel) (still : ∀ w i, ¬ M.corruptible w i) (C : Finset τ.Id) (l) (A) :
    (modelWith c M).adv E C ((modelWith c M).bearing.unanswered l) A = M.adv E C (M.bearing.unanswered l) (c.relay A) := by
  have e := unanswered_eq (M := M.bearing) h still C l A
  rwa [show modelWith c M.bearing = (modelWith c M).bearing from rfl, adv_bearing, adv_bearing] at e
end Refine.Feed
