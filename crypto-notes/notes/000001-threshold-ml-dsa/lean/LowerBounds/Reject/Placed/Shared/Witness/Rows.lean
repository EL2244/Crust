import LowerBounds.Reject.Placed.Shared.Witness.Basic
/-! # Rime's test on shared pieces between the two counts, at its row -/
noncomputable section
namespace LowerBounds.Reject.Placed.Shared
open LowerBounds.Reject.Discrete

/-- At the widths and stock pieces of the row for 3 of 5, Rime's test on a filtered challenge has a key-free proof, and
passes between once in 11.7 and once in 2.19 attempts. -/
theorem stock_at_row : ∃ M : Model 3 11 256 (Unit × Pieces), Row 170700000 stock M ∧ Filtered M ∧ Dealt stock M ∧
    SharedTest 170700000 2.2670 M ∧ M.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (1 / 11.7) ≤ M.passHonest ∧
    M.passHonest ≤ ENNReal.ofReal (1 / 2.19) := by
  obtain ⟨M, h1, h2, h3, h4⟩ := premises_met 170700000 2.2670 stock
  obtain ⟨t1, t2, t3, t4⟩ := testInClass.1 Unit M h1 h2 h3 h4
  exact ⟨M, h1, h2, h3, h4, t3, t4, noTestBelow.1 _ M h1 t1 t2 t3⟩

end LowerBounds.Reject.Placed.Shared
