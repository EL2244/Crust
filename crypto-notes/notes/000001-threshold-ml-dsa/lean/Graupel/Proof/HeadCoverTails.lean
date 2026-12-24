import Graupel.Proof.HeadCoverFall
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Finset Real

theorem mgf_le_poly {x : ℝ} (h : |x| ≤ 1 / 60) : uniformMean (fun φ => exp (x * unitValue φ)) ≤ ∑ m ∈ range 13,
    ((if m = 12 then 2 else 1) * x ^ m / m.factorial) * (moms.getD m 0 / 769 ^ 2) := by
  rw [← mean_poly]
  refine mean_mono fun φ => ?_
  have := exp_taylor (x * unitValue φ) (arg_le h φ)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this ⊢
  norm_num at this ⊢; linarith
theorem mgf_le {x : ℝ} (h : |x| ≤ 0.01) : uniformMean (fun φ => exp (x * unitValue φ)) ≤ exp (40787 / 10 * x ^ 2) := by
  have z0 := sq_nonneg x
  have z : x ^ 2 ≤ 0.0001 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have e := sum_le_exp_of_nonneg (x := 40787 / 10 * x ^ 2) (by positivity) 6
  have p := mgf_le_poly (h.trans (by norm_num))
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, List.getD_cons_zero, List.getD_cons_succ, moms] at e p
  norm_num at e p
  linarith [pow_succ_le z0 z 5, pow_nonneg z0 2, pow_nonneg z0 3, pow_nonneg z0 4, pow_nonneg z0 5]

def weight (i : Fin 219) : ℤ := if i.val < 40 then 1 else if i.val < 80 then 300 else if i.val < 120 then 90000 else 385727
theorem smooth_eq (φ : UnitDraws 219) : smooth φ = ∑ i, weight i * unitValue (φ i) := rfl
theorem weights : (∀ i, 0 ≤ weight i ∧ weight i ≤ 385727) ∧ ∑ i, weight i = 41799013 ∧
    ∑ i, weight i ^ 2 = 15053750134411 := by decide +kernel
end Graupel.Proof.Head.Cov

namespace Graupel.Proof.Head
open Finset Real Graupel.Proof.Head.Cov
theorem tails : Tails := by
  refine ⟨fun φ => ?_, fun f => ?_, fun x hx => ?_⟩
  · rw [smooth_eq, show (14169865407 : ℤ) = 41799013 * 339 by norm_num, ← weights.2.1, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (weights.1 i).1]
    exact mul_le_mul_of_nonneg_left (unit_le _) (weights.1 i).1
  · rw [← mean_equiv (Equiv.neg _) fun φ => f (smooth φ)]
    simp only [smooth_eq, Equiv.neg_apply, Pi.neg_apply, unit_neg, mul_neg, sum_neg_distrib]
  · have e (φ : UnitDraws 219) : exp (x * smooth φ) = ∏ i, exp (x * weight i * unitValue (φ i)) := by
      rw [← exp_sum, smooth_eq]; push_cast; simp only [mul_sum, mul_assoc]
    have s : ∑ i, (weight i : ℝ) ^ 2 = 15053750134411 := by exact_mod_cast weights.2.2
    simp only [e]
    rw [mean_prod fun i φ => exp (x * weight i * unitValue φ)]
    refine (prod_le_prod₀ (fun i _ => (mean_const 0).symm.le.trans (mean_mono fun _ => (exp_pos _).le))
      fun i _ => mgf_le (x := x * weight i) ?_).trans ?_
    · have w0 : (0 : ℝ) ≤ weight i := by exact_mod_cast (weights.1 i).1
      have w1 : (weight i : ℝ) ≤ 385727 := by exact_mod_cast (weights.1 i).2
      rw [abs_mul, abs_of_nonneg w0]; nlinarith [abs_nonneg x]
    · rw [← exp_sum, exp_le_exp]
      simp only [mul_pow, ← mul_sum, s]; linarith [sq_nonneg x]
end Graupel.Proof.Head
