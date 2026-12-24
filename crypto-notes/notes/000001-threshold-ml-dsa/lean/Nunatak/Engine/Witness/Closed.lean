import Nunatak.Engine.Statement.Closed
/-! # Where the engine's bound says nothing -/
namespace Nunatak.Engine.Labels.Witness

/-- At `2^61` asks to join, adopt or deal and `2^192` calls of the digest or the MAC, the slips alone pass 1. -/
theorem slips_pass_one (F : Field₂) (b : Budget) (h1 : b.requests = 2 ^ 61) (h2 : b.keys = 2 ^ 192) : 1 ≤ slipBound F b := by
  have hk : (5 : ℝ) / 8 ≤ keyTerm b := by
    unfold keyTerm; rw [h1, h2]; norm_num
  have hr : 0 ≤ roundSound F :=
    add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hd : 0 ≤ dealerTerm F b := by
    unfold dealerTerm; generalize roundSound F = r at hr; generalize (Fintype.card F.E - 2 ^ 16 : ℕ) = m; positivity
  have hs : 0 ≤ signerTerm F b := by unfold signerTerm; generalize hiddenSound F = x; positivity
  have a1 : (0 : ℝ) ≤ b.runs ^ 2 / 2 ^ 257 := by positivity
  have a2 : (0 : ℝ) ≤ b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512 := by positivity
  have a3 : (0 : ℝ) ≤ b.parts / 2 ^ 256 := by positivity
  have a4 : (0 : ℝ) ≤ b.bodies / Fintype.card F.E := by positivity
  simp only [slipBound, kindBound]
  linarith
end Nunatak.Engine.Labels.Witness
