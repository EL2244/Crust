import Moulin.Proof.Renyi.ChaosTay

open MeasureTheory Matrix Finset MvPolynomial
open scoped Nat

namespace Moulin.Proof.Renyi.Chi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def sd (v : ι → ℝ) (q : MP ι) : MP ι :=
  (1 / 2 : ℝ) • (transl v q + transl (-v) q) - q

lemma cosh_part {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ j ∈ range n, (1 + (-1) ^ (j + 1)) / 2 * (x ^ (j + 1) / ((j + 1)! : ℝ)) ≤ Real.cosh x - 1 := by
  have h1 : HasSum (fun j => x ^ j / (j ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun j => (-x) ^ j / (j ! : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have h3 : HasSum (fun j => (1 + (-1) ^ j) / 2 * (x ^ j / (j ! : ℝ))) (Real.cosh x) := by
    have e : (fun j : ℕ => (1 + (-1 : ℝ) ^ j) / 2 * (x ^ j / (j ! : ℝ))) =
        fun i => (x ^ i / (i ! : ℝ) + (-x) ^ i / (i ! : ℝ)) / 2 := by
      funext j; rw [neg_pow x j]; ring
    rw [e, Real.cosh_eq]
    exact (h1.add h2).div_const 2
  have h4 := sum_le_hasSum (range (n + 1)) (fun j _ => by
    have : (0 : ℝ) ≤ 1 + (-1) ^ j := by rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
    positivity) h3
  rw [sum_range_succ'] at h4
  norm_num at h4 ⊢; linarith

lemma tail_le (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) {m : ℝ}
    (h1 : nn (dv v q) ≤ √(sqn v * k) * m) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) :
    nn (∑ j ∈ range k, (c (j + 1) * ((j + 1)! : ℝ)⁻¹) • dvn v (j + 1) q) ≤
      (∑ j ∈ range k, c (j + 1) * (√(sqn v * k) ^ (j + 1) / ((j + 1)! : ℝ))) * m := by
  refine (nn_sum A _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hcj := hc (j + 1)
  rw [nn_smul A, abs_of_nonneg (by positivity), dvn_succ']
  have h2 := nn_dvn A (hq.dv A v) v j
  have h3 : nn (dvn v j (dv v q)) ≤ √(sqn v * k) ^ j * (√(sqn v * k) * m) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc _ ≤ c (j + 1) * ((j + 1)! : ℝ)⁻¹ * (√(sqn v * k) ^ j * (√(sqn v * k) * m)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

lemma sd_le (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (h1 : nn (dv v q) ≤ √(sqn v * k) * m) :
    nn (sd v q) ≤ (Real.cosh √(sqn v * k) - 1) * m := by
  have e : sd v q = ∑ j ∈ range k,
      ((fun j => ((1 : ℝ) + (-1) ^ j) / 2) (j + 1) * ((j + 1)! : ℝ)⁻¹) • dvn v (j + 1) q := by
    rw [sd, taylor hq, taylor hq, tay, tay, sum_range_succ', sum_range_succ']
    simp only [dvn_neg, dvn_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
      smul_add, smul_sum, smul_smul]
    have : q = (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • q := by rw [← add_smul]; norm_num
    have s : ∀ a b : MP ι, a + (1 / 2 : ℝ) • q + (b + (1 / 2 : ℝ) • q) - q = a + b := by
      intro a b; nth_rewrite 3 [this]; abel
    rw [s, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_smul]; congr 1; ring
  rw [e]
  refine (tail_le A hq v h1 (fun j => (1 + (-1) ^ j) / 2) fun j => ?_).trans ?_
  · rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
  · exact mul_le_mul_of_nonneg_right (cosh_part (Real.sqrt_nonneg _) k) hm

end Moulin.Proof.Renyi.Chi
