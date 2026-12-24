import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Common.Tools.GaussConv
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Centred.Statement.Offered
-- A copy of `Glaze.Centred.Game.Proof.Generated.PickNoise` at the constants of ML-DSA-87.
/-! # One noise for `m` noises -/
noncomputable section
namespace Glaze.Game.Generated.Pick
open Common hiding Vec
open Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {β : Type}

/-- The sum of `k` independent draws. -/
def total [AddCommMonoid β] (k : ℕ) (p : PMF β) : PMF β := (each k fun _ => p).map fun x => ∑ i, x i
theorem mean_conv [Add β] (p p' : PMF β) (g) : mean (conv p p') g = mean p fun a => mean p' fun b => g (a + b) := by
  simp only [conv, mean_bind', mean_pure']
section
variable [AddCommMonoid β] (p : PMF β)
theorem total_zero : total 0 p = pure 0 := ext_mean fun g => by simp [total, each]
theorem total_succ (k : ℕ) : total (k + 1) p = conv p (total k p) := sum_each_succ fun _ => p
theorem total_one : total 1 p = p := ext_mean fun g => by simp [total_succ, total_zero, mean_conv]
theorem total_add (k l : ℕ) : total (k + l) p = conv (total k p) (total l p) := by
  induction k with
  | zero => exact ext_mean fun g => by simp [total_zero, mean_conv]
  | succ k ih => rw [Nat.add_right_comm, total_succ, total_succ, ih]; exact ext_mean fun g => by simp only [mean_conv, add_assoc]
theorem total_pure (k : ℕ) : total k (pure 0 : PMF β) = pure 0 := by
  induction k with
  | zero => exact total_zero _
  | succ k ih => exact ext_mean fun g => by simp [total_succ, ih, mean_conv]
end
theorem total_pair (p p' : PMF ℤ) (k : ℕ) :
    total (k + 1) (indep₂ (fun _ => p) fun _ => p') = indep₂ (fun _ => total (k + 1) p) fun _ => total (k + 1) p' := by
  induction k with
  | zero => simp only [zero_add, total_one]
  | succ k ih => rw [total_succ, ih, ← Ladder.indep₂_conv, total_succ p (k + 1), total_succ p' (k + 1)]

theorem band_pow {a d e : ℝ} {k : ℕ} (d1 : delta a ≤ d) (d2 : d ≤ 1 / 4) (hk : 2 * (k * d) ≤ e) (e1 : e < 1) :
    ((1 + delta a) / (1 - delta a)) ^ k ≤ (1 - e)⁻¹ := by
  have d0 := delta_nonneg a
  generalize delta a = x at *
  have a : (1 + x) / (1 - x) ≤ (1 - 2 * x)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) a _).trans ?_
  have c : 1 - e ≤ (1 - 2 * x) ^ k := by
    refine le_trans ?_ ((one_add_mul_le_pow (a := -(2 * x)) (by linarith) k).trans_eq (by rw [sub_eq_add_neg]))
    have : (k : ℝ) * x ≤ k * d := mul_le_mul_of_nonneg_left d1 k.cast_nonneg
    linarith
  rw [inv_pow]
  exact inv_anti₀ (by linarith) c
theorem delta_first : delta 2 ≤ 2⁻¹ ^ 112 := delta_two_le.trans (by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
theorem delta_second : delta 1.562 ≤ 1.52 / 2 ^ 69 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  refine (delta_le_rpow (k := 68.4) (by norm_num) (by nlinarith) (by nlinarith)).trans
    (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, show (-68.4 * (5 : ℕ) : ℝ) = -(342 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, show (2 : ℝ) ^ 342 = (2 ^ 69) ^ 5 / 8 by rw [← pow_mul, eq_div_iff (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add],
    inv_div, div_pow]
  gcongr
  norm_num
/-- Up to nine noises against one. -/
theorem nine {k : ℕ} (hk : k ≤ 8) {v : ℚ → ℚ} (w₁ : 8 ≤ v ρ.width.1) (w₂ : 4.88 ≤ v ρ.width.2) :
    RatioLe (.ofReal (1 + 2⁻¹ ^ 53)) (total (k + 1) (wide ρ v)) (wide ρ fun x => (k + 1 : ℕ) * v x) := by
  have k8 : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  have one {c : ℚ} (α : ℝ) (hα : 1 ≤ α) (h : 2 * α ^ 2 ≤ c) :
      RatioLe (.ofReal ((1 + delta α) / (1 - delta α)) ^ k) (total (k + 1) (gauss √c)) (gauss √((k + 1 : ℕ) * c : ℚ)) := by
    have c0 : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) h
    have := (sum_gauss (s := √c) hα (by rwa [Real.sq_sqrt c0.le]) (Real.sqrt_pos.2 c0) k fun _ => 0).1
    rw [← Real.sqrt_mul c0.le, sum_const_zero, mul_comm] at this
    push_cast; exact this
  have pos {a : ℝ} (h : 1 ≤ a) : 0 ≤ (1 + delta a) / (1 - delta a) := div_nonneg (by linarith [delta_nonneg a]) (by linarith [delta_lt_one h])
  rw [wide, wide, gauss₂_eq, gauss₂_eq, total_pair]
  refine (ratioLe_indep₂ (fun _ => one 2 one_le_two (le_trans (by norm_num) (Rat.cast_le.2 w₁)))
    fun _ => one 1.562 (by norm_num) (le_trans (by norm_num) (Rat.cast_le.2 w₂))).mono ?_
  rw [← pow_mul, ← pow_mul, ← ENNReal.ofReal_pow (pos (by norm_num)), ← ENNReal.ofReal_pow (pos (by norm_num)),
    ← ENNReal.ofReal_mul (pow_nonneg (pos (by norm_num)) _)]
  have a := band_pow (k := k * 1792) (e := 2⁻¹ ^ 97) delta_first (by norm_num) (by push_cast; norm_num; linarith) (by norm_num)
  have b := band_pow (k := k * 2048) (e := 1.52 / 2 ^ 54) delta_second (by norm_num) (by push_cast; norm_num; linarith) (by norm_num)
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul a b (pow_nonneg (pos (by norm_num)) _) (by norm_num)).trans (by norm_num))

theorem rows_noise : ∀ ρ ∈ rows, ρ.T ≤ ρ.N ∧ ∀ a ∈ ρ.α₀, ρ.N - ρ.T ≤ 8 ∧ 8 ≤ ρ.variance ρ.width.1 (a / ρ.m) ∧ 4.88 ≤ ρ.variance ρ.width.2 (a / ρ.m) := by
  decide +kernel
/-- The estimate `u₀` of a deal may be drawn again. -/
theorem deal_again : deal ρ = (deal ρ).bind fun d => (ρ.α₀.elim (pure 0) fun _ => (wide ρ (ρ.var ∅)).map (∑ U, d.piece U + ·)).map
    fun y => ⟨d.piece, update d.estimate ∅ y⟩ := ext_mean fun g => by
  simp only [deal, mean_bind', mean_pure', mean_bind, mean_map]
  refine mean_congr _ fun s _ => ?_
  conv_lhs => rw [indep_update _ ∅]
  simp only [mean_bind, mean_map, Row.noise, if_true, disjoint_empty_right, filter_true]
  rfl
/-- A deal with `k` noises, against a deal with one noise beside `k - m` further noises. -/
theorem summed_ratio (row : ρ ∈ rows) {k : ℕ} (hk : ρ.m ≤ k) : RatioLe (.ofReal (1 + 2⁻¹ ^ 53)) (summed ρ k)
    ((deal ρ).bind fun d => (total (k - ρ.m) (ownNoise ρ)).map (shift d)) := by
  have left : summed ρ k = (deal ρ).bind fun d => ((total k (ownNoise ρ)).map fun y => if ρ.α₀ = none then 0 else ∑ U, d.piece U + y).map
      fun y => ⟨d.piece, update d.estimate ∅ y⟩ := ext_mean fun g => by
    simp only [summed, total, mean_bind', mean_pure', mean_bind, mean_map]
  have right : ((deal ρ).bind fun d => (total (k - ρ.m) (ownNoise ρ)).map (shift d)) = (deal ρ).bind fun d =>
      (conv (ρ.α₀.elim (pure 0) fun _ => (wide ρ (ρ.var ∅)).map (∑ U, d.piece U + ·)) (total (k - ρ.m) (ownNoise ρ))).map
      fun y => ⟨d.piece, update d.estimate ∅ y⟩ := ext_mean fun g => by
    conv_lhs => rw [deal_again]
    simp only [mean_bind, mean_map, mean_conv, shift, update_self, update_idem]
  rw [left, right]
  refine .bind_right _ fun d _ => .map ?_ _
  rcases z : ρ.α₀ with _ | a
  · refine .of_eq (ext_mean fun g => ?_) (ENNReal.one_le_ofReal.2 (by norm_num))
    simp [ownNoise, z, total_pure, mean_conv]
  · obtain ⟨m, w₁, w₂⟩ := (rows_noise ρ row).2 a z
    have e : ownNoise ρ = wide ρ (ρ.variance · (a / ρ.m)) := by simp [ownNoise, z]
    have e' : ρ.var ∅ = fun x => ρ.m * ρ.variance x (a / ρ.m) := funext fun x => by simp [Row.var, Row.noise, z]
    have := (((nine (v := (ρ.variance · (a / ρ.m))) m w₁ w₂).conv (.refl (total (k - ρ.m) (ownNoise ρ)))).map (∑ U, d.piece U + ·))
    rw [mul_one, ← e, ← total_add, ← Row.m, Nat.add_sub_cancel' hk, ← e'] at this
    convert this using 1 <;> exact ext_mean fun g => by simp [mean_conv, add_assoc]

end Glaze.Game.Generated.Pick
