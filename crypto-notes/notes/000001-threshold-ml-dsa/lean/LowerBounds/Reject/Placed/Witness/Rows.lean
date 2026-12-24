import LowerBounds.Reject.Placed.Witness.Basic
/-! # Rime's test between the two counts, at its row -/
noncomputable section
namespace LowerBounds.Reject.Placed
open LowerBounds.Reject.Discrete

/-- At the widths and stock key parts of the row for 5 of 5, Rime's test on a filtered challenge has a key-free proof, and
passes between once in 34.1 and once in 5.2 attempts. -/
theorem five_at_row : ∃ M : Model 5 11 256 Unit, Row 107200000 stock M ∧ Filtered M ∧ RimeTest 107200000 2.0245 M ∧
    M.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (1 / 34.1) ≤ M.passHonest ∧ M.passHonest ≤ ENNReal.ofReal (1 / 5.2) := by
  obtain ⟨M, h1, h2, h3⟩ := premises_met 5 107200000 2.0245 stock
  obtain ⟨t1, t2, t3, t4⟩ := testInClass.1.2.2.1 Unit M h1 h2 h3
  exact ⟨M, h1, h2, h3, t3, t4, noTestBelow.1.2.2.1 Unit M h1 t1 t2 t3⟩

end LowerBounds.Reject.Placed
