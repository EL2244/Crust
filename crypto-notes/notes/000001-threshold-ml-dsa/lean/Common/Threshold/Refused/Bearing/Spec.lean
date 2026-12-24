import Common.Threshold.Refused.Witness.Spec
import Common.Threshold.Refused.Statement.Bearing
/-! # The model that bears all corrupt parties: a witness and a control

The toys are those of Witness/Spec. -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function

/-- The toy once accepts its first command to reshare. With machine false corrupt, one such command before a forgery has
chance 0 in the game as it stands and 1 in the model that bears all corrupt parties, at each level. -/
def BearingWon : Prop := let M := static once
  let A : Adversary (scheme once) (Forgery toy) := fun _ => do let _ ← send true (.inl leave); pure ⟨home, (), ()⟩
  ∀ level, M.adv .closed {false} (M.unapproved level) A = 0 ∧ M.adv .closed {false} (M.bearing.unapproved level) A = 1
/-- The toy sly gives its bit away after the command to leave, so that the loss is real. One adversary names both bits
with chance 1 in the model that bears all corrupt parties, and each adversary has a chance of at most 1/2 in the game as it stands. So a
bound on the game as it stands does not carry over to this model by itself. The goal here is secrecy, not forgery. -/
def BearingNeedsProof : Prop := let M := static sly
  (∃ A, M.adv .closed {false} (named M.bearing) A = 1) ∧ ∀ A, M.adv .closed {false} (named M) A ≤ 1 / 2
end Common.Threshold.Refused.Witness
