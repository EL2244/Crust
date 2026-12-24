import RimeCapped.Levers.Earned.Any.Proof.Rows.Plan
/-! # The variance of a rest at row 5 -/
namespace RimeCapped.Levers.Earned.AnySet.Rows
open Finset Real
open Levers.Any
open RimeCapped.Any.Rows (count classes sum_split card_parts cast_classes restOf)

theorem rest_ok : ∀ r ∈ rows, r.shape.gam ≠ 0 ∧ restOf r.T r.shape = r.shape.m0 := by decide +kernel
theorem rests : Rests := fun r hr t C i S hi => by
  rw [Levers.Any.Rows.restVar_eq hi, ← (rest_ok r hr).2, restOf, if_neg (rest_ok r hr).1, cast_classes]
  push_cast [apply_ite ((↑) : ℚ → ℝ)]
  rfl

theorem widths : AnySet.Widths := by
  intro r hr t C G
  obtain ⟨a, b, c⟩ := (by decide +kernel : ∀ r ∈ rows, r.X1 = 28296000 ∧ r.X2 = 3107300 ∧ ⌈r.shape.m0 * r.X1⌉₊ = r.R1 ∧ ⌈r.shape.m0 * r.X2⌉₊ = r.R2) r hr
  have k (x : ℝ) (hx : 0 ≤ x) (g : ℝ) : kept √x (g * 0) = x := by rw [kept, mul_zero, add_zero, one_div, inv_inv, Real.sq_sqrt hx]
  refine ⟨c, ?_, ?_⟩
  · show _ ≤ √(kept √((r.X1 : ℝ) / 2 ^ 20) (_ * 0) - _)
    rw [k _ (by positivity), a]; apply Real.le_sqrt_of_sq_le; norm_num
  · show _ ≤ √(kept √((r.X2 : ℝ) / 2 ^ 20) (_ * 0) - _)
    rw [k _ (by positivity), b]; apply Real.le_sqrt_of_sq_le; norm_num

theorem parties_le : ∀ r ∈ rows, r.shape.N ≤ 10 := by decide +kernel
theorem card_small {r : Ints} (hr : r ∈ rows) (t : Programs r) (C) :
    Fintype.card (PieceSet (r.sharing t C)) + Fintype.card (Group (r.sharing t C)) ≤ 2 ^ 12 := by
  have k : Fintype.card (Finset (Fin r.shape.N)) ≤ 2 ^ 10 := by
    rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (parties_le r hr)
  exact (add_le_add ((Fintype.card_subtype_le _).trans k) ((Fintype.card_subtype_le _).trans k)).trans (by norm_num)
end RimeCapped.Levers.Earned.AnySet.Rows
