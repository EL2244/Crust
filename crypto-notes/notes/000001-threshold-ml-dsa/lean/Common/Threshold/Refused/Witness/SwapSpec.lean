import Common.Threshold.Refused.Witness.Spec
import Common.Threshold.Refused.Statement.Deaf
/-! # Commands to reshare that a scheme does not read: a witness and a control

The toys are those of Witness/Spec. The control tests the condition on steps. Refused/Controls has the controls for the
conditions on the model's rules. -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function

/-- Replies to each input with the refusal, and raises its flag. -/
def marking (_ : Command toy ⊕ Unit) (s : Bool × Bool) : Option Bool × Bool × Bool := (none, s.1, true)
/-- One command to leave, then a forgery. -/
def spoils : Adversary (scheme marking) (Forgery toy) := fun _ => do let _ ← send true (.inl leave); pure ⟨home, (), ()⟩
/-- This toy changes its state at a refusal, so no forecast meets the condition of the sieve, but it does not read the
command. With machine false corrupt, at each level the adversary has chance 0 in the game as it stands, 1 in the stricter
game, and 1 in the game as it stands behind the swap. -/
def SwapWon : Prop := let M := static marking; M.Deaf ∧ (∀ told, ¬ M.Foretold ⟨none, told⟩ {false}) ∧ ∀ level,
  M.adv .closed {false} (M.unapproved level) spoils = 0 ∧
  M.adv .closed {false} (M.unapproved level).voided spoils = 1 ∧
  M.adv .closed {false} (M.unapproved level) ((scheme marking).swap.run spoils) = 1
/-- The toy sly reads the command. One adversary has the stricter chance 1, and each adversary has a chance of at most
1/2 in the game as it stands. -/
def NeedsDeaf : Prop := let M := static sly; ¬ M.Deaf ∧ (∃ A, M.adv .closed {false} (named M).voided A = 1) ∧
  ∀ A, M.adv .closed {false} (named M) A ≤ 1 / 2
end Common.Threshold.Refused.Witness
