import Sylvanite.Spec.Lemmas.Math.Projection.Cells
/-! # One row of the projection: the mean of `theta` is at most `μ`, whatever the mask -/

namespace Sylvanite.Math.Projection
open Real Finset

variable {Ω : Type*} [Fintype Ω] {e : Ω → ℤ}

theorem IsBin1.mem (he : IsBin1 e) (ω : Ω) : e ω = 0 ∨ e ω = 1 ∨ e ω = -1 := by
  classical
  have h : univ.filter (e · = 0) ∪ (univ.filter (e · = 1) ∪ univ.filter (e · = -1)) = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · have := he.zero; have := he.pos; have := he.neg; omega
    · simp only [disjoint_filter]; intro x _ h; omega
    · simp only [disjoint_union_right, disjoint_filter]; constructor <;> (intro x _ h; omega)
  have := h ▸ mem_univ ω
  simpa using this

theorem IsBin1.card_pos (he : IsBin1 e) : 0 < Fintype.card Ω :=
  haveI := he.nonempty; Fintype.card_pos

/-- The sum of any function of a Bin_1 entry. -/
theorem IsBin1.sum_eq {K : Type*} [Field K] [CharZero K] (he : IsBin1 e) (f : ℤ → K) :
    ∑ ω, f (e ω) = Fintype.card Ω * (f 0 / 2 + f 1 / 4 + f (-1) / 4) := by
  classical
  have h : ∀ ω, f (e ω) = (if e ω = 0 then f 0 else 0) + (if e ω = 1 then f 1 else 0)
      + (if e ω = -1 then f (-1) else 0) := by
    intro ω; rcases he.mem ω with h | h | h <;> simp [h]
  have h0 : (#{ω | e ω = 0} : K) = Fintype.card Ω / 2 := by
    rw [← he.zero]; push_cast; ring
  have h1 : (#{ω | e ω = 1} : K) = Fintype.card Ω / 4 := by
    rw [← he.pos]; push_cast; ring
  have h2 : (#{ω | e ω = -1} : K) = Fintype.card Ω / 4 := by
    rw [← he.neg]; push_cast; ring
  simp_rw [h, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, h0, h1, h2]
  ring

theorem IsBin1.sum_cexp (he : IsBin1 e) (φ : ℝ) :
    ∑ ω, Complex.exp ((e ω * φ : ℝ) * Complex.I) = ((Fintype.card Ω * cos (φ / 2) ^ 2 : ℝ) : ℂ) := by
  rw [he.sum_eq (fun k : ℤ => Complex.exp ((k * φ : ℝ) * Complex.I)), cos_sq,
    show 2 * (φ / 2) = φ by ring]
  push_cast
  simp only [Complex.cos, zero_mul, Complex.exp_zero, one_mul, neg_mul]
  ring

/-- The characteristic function of a Bin_1 combination. -/
theorem IsBin1.sum_cos {ι : Type*} [Fintype ι] [DecidableEq ι] (he : IsBin1 e) (φ : ι → ℝ) (a : ℝ) :
    ∑ ρ : ι → Ω, cos (∑ j, e (ρ j) * φ j + a)
      = (Fintype.card Ω : ℝ) ^ Fintype.card ι * (cos a * ∏ j, cos (φ j / 2) ^ 2) := by
  have h1 : ∀ ρ : ι → Ω, cos (∑ j, e (ρ j) * φ j + a)
      = (Complex.exp (a * Complex.I) * ∏ j, Complex.exp ((e (ρ j) * φ j : ℝ) * Complex.I)).re := by
    intro ρ
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; rw [add_mul, sum_mul]; ring
  simp_rw [h1]
  rw [← Complex.re_sum, ← mul_sum,
    ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
      (fun j ω => Complex.exp ((e ω * φ j : ℝ) * Complex.I))]
  simp_rw [he.sum_cexp]
  rw [← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, prod_mul_distrib, prod_const, card_univ]
  ring

/-- Weighted AM-GM with weights `σ j ^ 2 / ‖σ‖²`. -/
theorem prod_le_weighted {ι : Type*} [Fintype ι] (σ x : ι → ℝ) (hσ : 1 ≤ ∑ j, σ j ^ 2)
    (h0 : ∀ j, 0 ≤ x j) (h1 : ∀ j, x j ≤ 1) :
    ∏ j, x j ≤ ∑ j, σ j ^ 2 / (∑ i, σ i ^ 2) * x j ^ max 1 (1 / σ j ^ 2) := by
  set S := ∑ i, σ i ^ 2 with hS
  have hS0 : 0 < S := by linarith
  refine le_trans ?_ (geom_mean_le_arith_mean_weighted univ (fun j => σ j ^ 2 / S)
    (fun j => x j ^ max 1 (1 / σ j ^ 2)) (fun j _ => by positivity)
    (by rw [← sum_div, ← hS, div_self hS0.ne']) (fun j _ => rpow_nonneg (h0 j) _))
  refine prod_le_prod₀ (fun j _ => h0 j) fun j _ => ?_
  rw [← rpow_mul (h0 j)]
  have hle : σ j ^ 2 ≤ S := single_le_sum (f := fun i => σ i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  have hp : max 1 (1 / σ j ^ 2) * (σ j ^ 2 / S) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hS0, max_mul_of_nonneg _ _ (sq_nonneg _)]
    refine max_le (by linarith) (le_trans ?_ hσ)
    rw [one_div]; exact inv_mul_le_one_of_le₀ le_rfl (sq_nonneg _)
  calc x j = x j ^ (1 : ℝ) := (rpow_one _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_ge' (h0 j) (h1 j) (by positivity) hp

theorem gsum_abs (t c u p : ℝ) : gsum t c |u| p = gsum t c u p := by
  rcases abs_choice u with h | h <;> rw [h]
  simp only [gsum, mul_neg, neg_div, cos_neg]

/-- One row. `σ` is the centred vector in units of `B`, `c'` the modulus in the same units. -/
theorem row_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (he : IsBin1 e) {t c c' μ : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hG : Good t c μ) (hcc : c ≤ c') (σ : ι → ℝ)
    (hσ : 1 ≤ ∑ j, σ j ^ 2) (hσc : ∀ j, |σ j| ≤ c' / 2) (y : ℝ) :
    ∑ ρ : ι → Ω, theta t c' (∑ j, e (ρ j) * σ j + y)
      ≤ (Fintype.card Ω : ℝ) ^ Fintype.card ι * μ := by
  have hc' : 0 < c' := hc.trans_le hcc
  set N : ℝ := (Fintype.card Ω : ℝ) ^ Fintype.card ι
  have hN : 0 ≤ N := by positivity
  set S := ∑ i, σ i ^ 2 with hS
  have hS0 : 0 < S := by linarith
  have hL := hasSum_sum (s := (univ : Finset (ι → Ω)))
    fun ρ _ => hasSum_theta ht hc' (∑ j, e (ρ j) * σ j + y)
  have hR : HasSum (fun m : ℤ => N * ∑ j, σ j ^ 2 / S *
      (coef t c' m * (cos (π * m * σ j / c') ^ 2) ^ max 1 (1 / σ j ^ 2)))
      (N * ∑ j, σ j ^ 2 / S * gsum t c' (σ j) (max 1 (1 / σ j ^ 2))) :=
    (hasSum_sum fun j _ => (summable_gsum ht hc' (by positivity) (σ j)).hasSum.mul_left _).mul_left _
  refine (hasSum_le (fun m => ?_) hL hR).trans (mul_le_mul_of_nonneg_left ?_ hN)
  · have harg : ∀ ρ : ι → Ω, 2 * π * m * (∑ j, e (ρ j) * σ j + y) / c'
        = ∑ j, e (ρ j) * (2 * π * m * σ j / c') + 2 * π * m * y / c' := by
      intro ρ; rw [mul_add, add_div, mul_sum, sum_div]; congr 1
      exact sum_congr rfl fun j _ => by ring
    simp_rw [harg]
    rw [← mul_sum, he.sum_cos]
    have hw := prod_le_weighted σ (fun j => cos (π * m * σ j / c') ^ 2) hσ
      (fun j => sq_nonneg _) (fun j => cos_sq_le_one _)
    have hp : 0 ≤ ∏ j, cos (π * m * σ j / c') ^ 2 := prod_nonneg fun j _ => sq_nonneg _
    have he2 : ∀ j, 2 * π * m * σ j / c' / 2 = π * m * σ j / c' := fun j => by ring
    simp_rw [he2, mul_left_comm (σ _ ^ 2 / S), ← mul_sum]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (coef_pos ht hc' m).le) hN
    exact (mul_le_of_le_one_left hp (cos_le_one _)).trans hw
  · calc _ ≤ ∑ j, σ j ^ 2 / S * μ := by
          refine sum_le_sum fun j _ => ?_
          rcases eq_or_ne (σ j) 0 with h | h
          · simp [h]
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := hG c' |σ j| hcc (abs_pos.2 h) (hσc j)
            rwa [gsum_abs, sq_abs] at this
      _ = μ := by rw [← sum_mul, ← sum_div, ← hS, div_self hS0.ne', one_mul]

end Sylvanite.Math.Projection
