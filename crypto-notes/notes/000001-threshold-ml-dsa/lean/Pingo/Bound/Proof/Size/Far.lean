import Pingo.Bound.Proof.Size.Tail
/-! # Scores far from their mean -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Bound.Size
open Real Common Finset Pingo.Coin Pingo.Scores Pingo.Relation Pingo.Scores.Proof
open scoped ENNReal

lemma means (b : ℕ) : (meanPlus b : ℝ) / 2 ^ 30 ≤ -((b : ℝ) ^ 2 * log 2 / 2 ^ 37) + 0.01 + (b : ℝ) ^ 2 / 2 ^ 60 ∧
    (meanMinus b : ℝ) / 2 ^ 30 ≤ (b : ℝ) ^ 2 * log 2 / 2 ^ 37 + 0.01 + (b : ℝ) ^ 2 / 2 ^ 60 := by
  have l1 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (b : ℝ))
  have l2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (sq_nonneg (b : ℝ))
  constructor
  · have a := le_div_succ (x := (b : ℝ) ^ 2 * 0.6931471803 / 2 ^ 7) (n := b ^ 2 * 6931471803) (d := 10 ^ 10 * 2 ^ 7) (by norm_num)
      (by push_cast; linarith)
    rw [meanPlus, Int.cast_sub, Int.cast_natCast]
    rw [Nat.cast_add _ 1] at a
    generalize b ^ 2 * 6931471803 / (10 ^ 10 * 2 ^ 7) = u at a ⊢
    push_cast at a ⊢
    linarith [sq_nonneg (b : ℝ)]
  · have c : ((b ^ 2 * 6931471808 / (10 ^ 10 * 2 ^ 7) : ℕ) : ℝ) ≤ (b ^ 2 * 6931471808 : ℕ) / (10 ^ 10 * 2 ^ 7 : ℕ) := Nat.cast_div_le
    rw [meanMinus, Int.cast_add, Int.cast_natCast, Nat.cast_add _ 1]
    generalize b ^ 2 * 6931471808 / (10 ^ 10 * 2 ^ 7) = u at c ⊢
    push_cast at c ⊢
    linarith [sq_nonneg (b : ℝ)]

/-- One score beyond `30 B`, with the weight `e^{δ n}` or one. -/
lemma far_one {r : Row} (b1 : 15 * 2 ^ 14 ≤ r.Bt) (b2 : r.Bt ≤ 45 * 2 ^ 14) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ delta) :
    mean (pi1 (dev r)) (fun n => ind (30 * dev r < |n * delta + dev r ^ 2 / 2|) * rise c n) ≤ 2⁻¹ ^ 630 + 2⁻¹ ^ 630 := by
  have d := delta_mem
  have d0 := Scores.Proof.delta_pos
  set σ : ℝ := r.Bt / 2 ^ 14 with hσ
  have σ1 : 15 ≤ σ := by rw [hσ, le_div_iff₀ (by positivity)]; exact_mod_cast b1
  have σ2 : σ ≤ 45 := by rw [hσ, div_le_iff₀ (by positivity)]; exact_mod_cast b2
  have σ0 : 0 < σ := by linarith
  have B : dev r = σ * delta := by rw [dev, varpi, hσ]; field_simp
  have v : (var r.Bt : ℝ) = σ ^ 2 := by simp [var, hσ]
  obtain ⟨m1, m2⟩ := means r.Bt
  rw [show (r.Bt : ℝ) ^ 2 * log 2 / 2 ^ 37 = σ ^ 2 * delta / 2 by rw [hσ, delta]; ring,
    show (r.Bt : ℝ) ^ 2 / 2 ^ 60 = σ ^ 2 / 2 ^ 32 by rw [hσ]; ring] at m1 m2
  set t := 29 / σ with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t * σ = 29 := by rw [ht]; field_simp
  have t2 : t ≤ 2 := by rw [ht, div_le_iff₀ σ0]; linarith
  have s2 : σ ^ 2 ≤ 2025 := by nlinarith
  have pt (n : ℤ) : ind (30 * dev r < |n * delta + dev r ^ 2 / 2|) * rise c n ≤
      .ofReal (exp (t * (σ ^ 2 * delta / 2 - 30 * σ))) * rise (c + t) n +
        .ofReal (exp (-(t * (σ ^ 2 * delta / 2 + 30 * σ)))) * rise t (-n) := by
    by_cases h : 30 * dev r < |n * delta + dev r ^ 2 / 2|
    swap; · rw [ind_neg h, zero_mul]; exact zero_le
    rw [ind_pos h, one_mul, rise, rise, rise, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      ← exp_add]
    rw [B, show (n : ℝ) * delta + (σ * delta) ^ 2 / 2 = (n + σ ^ 2 * delta / 2) * delta by ring, abs_mul, abs_of_pos d0,
      ← mul_assoc, mul_lt_mul_iff_left₀ d0, lt_abs] at h
    rcases h with h | h
    · exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith)))
    · have : (n : ℝ) ≤ 0 := by nlinarith
      exact le_add_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by push_cast; nlinarith)))
  refine (mean_mono _ fun n _ => pt n).trans ?_
  rw [mean_add, mean_mul, mean_mul, ← mean_map (pi1 (dev r)) Neg.neg (rise t)]
  have u0 : 0 ≤ c + t := by linarith
  refine add_le_add ((mul_le_mul_right ((plus_le rfl (rise_mono u0)).trans (rounded_rise u0 _ _)) _).trans ?_)
    ((mul_le_mul_right ((minus_le (B := dev r) rfl (rise_mono t0)).trans (rounded_rise t0 _ _)) _).trans ?_) <;>
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, v] <;> refine ofReal_exp_le ?_
  · have a := mul_le_mul_of_nonneg_right m1 u0
    have e : σ ^ 2 * (c + t) ^ 2 = σ ^ 2 * c ^ 2 + 58 * (σ * c) + 841 := by linear_combination (2 * σ * c + t * σ + 29) * t1
    have f : σ * c ≤ 0.122 := by nlinarith
    have g : σ ^ 2 * c ^ 2 ≤ 0.015 := by nlinarith [mul_nonneg σ0.le c0]
    have k : 0 ≤ σ ^ 2 * delta * c := by positivity
    push_cast
    nlinarith
  · have a := mul_le_mul_of_nonneg_right m2 t0
    have e : σ ^ 2 * t ^ 2 = 841 := by linear_combination (t * σ + 29) * t1
    push_cast
    nlinarith

lemma far_sum {r : Row} (b1 : 15 * 2 ^ 14 ≤ r.Bt) (b2 : r.Bt ≤ 45 * 2 ^ 14) {h : ℕ} (hh : h ≤ 17) {c : ℝ} (c0 : 0 ≤ c)
    (c1 : c ≤ delta) (one : mean (pi1 (dev r)) (rise c) = 1) : mean (indep fun _ : Fin h => pi1 (dev r))
      (fun n => ind (∃ i, 30 * dev r < |n i * delta + dev r ^ 2 / 2|) * ∏ i, rise c (n i)) ≤ 17 * (2⁻¹ ^ 630 + 2⁻¹ ^ 630) := by
  classical
  calc _ ≤ mean (indep fun _ : Fin h => pi1 (dev r)) fun n => ∑ j, ∏ i,
        (if i = j then ind (30 * dev r < |n i * delta + dev r ^ 2 / 2|) else 1) * rise c (n i) := by
        refine mean_mono _ fun n _ => ?_
        simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, ← sum_mul]
        refine mul_le_mul_left ?_ _
        by_cases e : ∃ i, 30 * dev r < |n i * delta + dev r ^ 2 / 2|
        · obtain ⟨i, hi⟩ := e
          exact (ind_le_one _).trans ((ind_pos hi).ge.trans (single_le_sum (f := fun j =>
            ind (30 * dev r < |n j * delta + dev r ^ 2 / 2|)) (fun _ _ => zero_le) (mem_univ i)))
        · rw [ind_neg e]; exact zero_le
    _ ≤ ∑ _j : Fin h, (2⁻¹ ^ 630 + 2⁻¹ ^ 630) := by
        rw [mean_sum]
        refine sum_le_sum fun j _ => ?_
        rw [mean_indep_prod _ fun i (n : ℤ) => (if i = j then ind (30 * dev r < |n * delta + dev r ^ 2 / 2|) else 1) * rise c n,
          ← mul_prod_erase _ _ (mem_univ j), prod_eq_one fun i hi => by simp [ne_of_mem_erase hi, one], mul_one]
        simpa using far_one b1 b2 c0 c1
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hh) _

end Pingo.Bound.Size
