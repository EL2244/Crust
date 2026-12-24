import Glaze.Links.Statement.Samples

/-! # The figures for lost marks on samples -/

noncomputable section

namespace Glaze.Links

open Finset

theorem Stage.lt_rpow {x y : ℝ} (k m : ℕ) (hy : y * k = -m) (h : x ^ k * 2 ^ m < 1) : x < 2 ^ y := by
  refine lt_of_pow_lt_pow_left₀ k (by positivity) ?_
  rwa [← Real.rpow_natCast ((2 : ℝ) ^ y), ← Real.rpow_mul (by norm_num), hy, Real.rpow_neg (by norm_num), Real.rpow_natCast,
    ← one_div, lt_div_iff₀ (by positivity)]

theorem missBound_mono (n B : ℕ) {F F' : ℕ} (h : F ≤ F') : missBound n F B ≤ missBound n F' B := by
  have : (F : ℝ) ≤ F' := Nat.cast_le.2 h
  unfold missBound
  refine add_le_add le_rfl (le_trans (sum_le_sum fun i _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) fun _ _ _ => by positivity))
  gcongr

theorem Stage.div_lt_rpow {x y z : ℝ} (k m : ℕ) (x0 : 0 < x) (hy : (z - y) * k = -m) (h : (1 / x) ^ k * 2 ^ m < 1) :
    2 ^ y / x < 2 ^ z := by
  have := Stage.lt_rpow k m hy h
  rwa [Real.rpow_sub two_pos, div_lt_div_iff₀ x0 (by positivity), one_mul, ← div_lt_iff₀ x0] at this

set_option exponentiation.threshold 5000 in
theorem missFigures : MissFigures := by
  have h1 : (2 : ℝ) ^ (23.7 : ℝ) / Samples.P ^ 5 < 2 ^ (-195.8 : ℝ) :=
    Stage.div_lt_rpow 2 439 (by norm_num [Samples.P]) (by norm_num) (by norm_num [Samples.P])
  have h2 : (2 : ℝ) ^ (23.7 : ℝ) / Samples.Q ^ 2 < 2 ^ (-240.2 : ℝ) :=
    Stage.div_lt_rpow 10 2639 (by norm_num [Samples.Q]) (by norm_num) (by norm_num [Samples.Q])
  refine ⟨Stage.lt_rpow 5 453 (by norm_num) ?_, Stage.lt_rpow 5 412 (by norm_num) ?_,
    Stage.lt_rpow 10 677 (by norm_num) ?_, Stage.lt_rpow 5 119 (by norm_num) ?_,
    fun F hF => lt_of_lt_of_le ?_ (missBound_mono 20 _ hF), ?_, ?_, ?_, h1, h2⟩ <;>
  norm_num [missBound, sum_range_succ, Nat.choose]

end Glaze.Links

end
