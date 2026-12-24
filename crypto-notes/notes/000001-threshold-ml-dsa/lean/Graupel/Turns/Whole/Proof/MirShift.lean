import Graupel.Turns.Whole.Statement.Layers.Sums
/-! # Graupel with tokens: the coefficients of the polynomial that is 1 at 0 and 0 at each corrupt party -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Common Polynomial
open Graupel.Proof.Up.Tokens (away)
theorem away_bad {C : Finset Party} {j : Party} (h : j ∈ C) : away C j = 0 := by
  have prime : q.Prime := by norm_num [q]
  refine prod_eq_zero h (sub_eq_zero.2 (ZMod.coe_mul_inv_eq_one _ ?_).symm)
  exact ((Nat.Prime.coprime_iff_not_dvd prime).2 (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := j.2; unfold q; omega))).symm
theorem away_sum (C : Finset Party) {f : ℕ} (h : #C ≤ f) :
    ∃ c : Fin f → Fq, ∀ j, away C j = 1 + ∑ k, ((j.val + 1 : ℕ) : Fq) ^ (k.val + 1) * c k := by
  let P : Fq[X] := ∏ k ∈ C, (1 - X * Polynomial.C ((k.val + 1 : ℕ) : Fq)⁻¹)
  have value (x : Fq) : P.eval x = ∏ k ∈ C, (1 - x * ((k.val + 1 : ℕ) : Fq)⁻¹) := by
    simp only [P, eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C]
  have degree : P.natDegree < f + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le ..).trans (le_trans (sum_le_card_nsmul _ _ 1 fun k _ => ?_) (by simpa using h)))
    exact (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans natDegree_X_le))
  have zero : P.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, value]; simp
  refine ⟨fun k => P.coeff (k + 1), fun j => ?_⟩
  rw [away, ← value, eval_eq_sum_range' degree, sum_range_succ', zero, pow_zero, mul_one, add_comm, sum_range]
  exact congrArg _ (sum_congr rfl fun k _ => mul_comm ..)
end Graupel.Turns.Whole.Mirror
