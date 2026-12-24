import MoulinHelped.Adaptive.Model.Solver
import MoulinHelped.Adaptive.Proof.Static
/-! # The patch for a packed batch keeps the last three values of the check

This module states the claim `ChecksKept`: the move of the check's own values keeps the last three values.
`PackedSolveCheck`, in the same folder, proves it. -/
open Moulin MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Packed.Solve
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (total : OutputShares) (y : Course)

/-- The move of the check's own values keeps the last three values. -/
def ChecksKept : Prop := ∀ [Bad] (G : Setup) (t : Task G) (y : Course) (u : Vals) (U : Dealt), Sized t → Lists t y →
  (∀ e ∈ Icc 1 (plan t).k2, y.r₂ ≠ (e : Kp)) → (∀ n < (count t true).1 - 8, U true n = (withCheck t y u n).1) →
  (∀ n, (count t true).1 ≤ n → U true n = 0) → lastThree t y U = lastThree t y 0
end MoulinHelped.Adaptive.Packed.Solve
