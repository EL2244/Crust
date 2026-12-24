import Common.Laws
import Moulin.Proof.Majority.Alg.Field
open Common
noncomputable section
namespace MoulinMajority.Check.Check
open Classical Finset
open scoped ENNReal
attribute [local irreducible] instFintypeF4

theorem mean_flat_mem {K : Type} [Fintype K] [Nonempty K] (Z : Finset K) :
    mean (unif K) (fun r => if r ∈ Z then 1 else 0) = (#Z : ℝ≥0∞) / Fintype.card K := by
  simp only [mean, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_fintype, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
theorem mean_coin {Z : Finset Kp} {n : ℕ} (h : #Z ≤ n) :
    mean (unif Kp) (fun r => if r ∈ Z then 1 else 0) ≤ (n : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 := by
  rw [mean_flat_mem, card_F4, Nat.cast_pow]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 h) _
end MoulinMajority.Check.Check
