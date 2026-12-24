import Glaze.Game.Statement.Generated
import Glaze.Game.Proof.Keys
import Common.Tools.GaussConv
import Common.Ladder.Proof.Convolve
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

theorem band_pow {k : ℕ} (hk : k ≤ 2 ^ 15) : ((1 + delta 2) / (1 - delta 2)) ^ k ≤ 1 + 2⁻¹ ^ 53 := by
  have d0 := delta_nonneg 2
  have d1 : delta 2 ≤ 2⁻¹ ^ 112 := delta_two_le.trans (by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  generalize delta 2 = d at *
  have d2 : d ≤ 1 / 4 := d1.trans (by norm_num)
  have a : (1 + d) / (1 - d) ≤ (1 - 2 * d)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) a _).trans ?_
  have c : (1 - 2⁻¹ ^ 54 : ℝ) ≤ (1 - 2 * d) ^ k := by
    refine le_trans ?_ ((one_add_mul_le_pow (a := -(2 * d)) (by linarith) k).trans_eq (by rw [sub_eq_add_neg]))
    have : (k : ℝ) * d ≤ 2 ^ 15 * 2⁻¹ ^ 112 := mul_le_mul (by exact_mod_cast hk) d1 d0 (by norm_num)
    have : (2 : ℝ) * (2 ^ 15 * 2⁻¹ ^ 112) ≤ 2⁻¹ ^ 54 := by norm_num
    linarith
  rw [inv_pow]
  exact (inv_anti₀ (by norm_num) c).trans (by norm_num)
/-- Seven noises against one. -/
theorem seven : RatioLe (.ofReal (1 + 2⁻¹ ^ 53)) (total 7 (wide (100 / 7))) (wide 100) := by
  have one (c : ℝ) (hc : 1 ≤ c) : RatioLe (.ofReal ((1 + delta 2) / (1 - delta 2)) ^ 6) (total 7 (gauss (√(100 / 7) * c))) (gauss (√100 * c)) := by
    have s := Real.sq_sqrt (show (0 : ℝ) ≤ 100 / 7 by norm_num)
    have := (sum_gauss (s := √(100 / 7) * c) (α := 2) (by norm_num) (by rw [mul_pow, s]; nlinarith) (by positivity) 6 fun _ => 0).1
    have e : √(100 / 7) * c * √((6 : ℕ) + 1) = √100 * c := by
      rw [mul_right_comm, ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [e, sum_const_zero] at this
    exact this
  rw [wide, wide, gauss₂_eq, gauss₂_eq, total_pair]
  refine (ratioLe_indep₂ (fun _ => one _ (by norm_num)) fun _ => one _ (by norm_num)).mono ?_
  rw [← pow_add, ← pow_mul, ← ENNReal.ofReal_pow (div_nonneg (by linarith [delta_nonneg 2]) (by linarith [delta_lt_one (a := 2) (by norm_num)]))]
  exact ENNReal.ofReal_le_ofReal (band_pow (by norm_num))

theorem rows_noise : ∀ ρ ∈ rows, ρ.T ≤ ρ.N ∧ (ρ.α₀ = none ∨ ρ.α₀ = some 100 ∧ ρ.m = 7) := by decide +kernel
/-- The estimate `u₀` of a deal may be drawn again. -/
theorem deal_again : deal ρ = (deal ρ).bind fun d => (ρ.α₀.elim (pure 0) fun a => (wide a).map (∑ U, d.piece U + ·)).map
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
      (conv (ρ.α₀.elim (pure 0) fun a => (wide a).map (∑ U, d.piece U + ·)) (total (k - ρ.m) (ownNoise ρ))).map
      fun y => ⟨d.piece, update d.estimate ∅ y⟩ := ext_mean fun g => by
    conv_lhs => rw [deal_again]
    simp only [mean_bind, mean_map, mean_conv, shift, update_self, update_idem]
  rw [left, right]
  refine .bind_right _ fun d _ => .map ?_ _
  obtain none | ⟨some, m⟩ := (rows_noise ρ row).2
  · refine .of_eq (ext_mean fun g => ?_) (ENNReal.one_le_ofReal.2 (by norm_num))
    simp [ownNoise, none, total_pure, mean_conv]
  · have e : ownNoise ρ = wide (100 / 7) := by simp [ownNoise, some, m]
    have := ((seven.conv (.refl (total (k - 7) (wide (100 / 7))))).map (∑ U, d.piece U + ·))
    rw [mul_one, ← total_add, Nat.add_sub_cancel' (m ▸ hk)] at this
    rw [e, some, m]
    convert this using 1 <;> exact ext_mean fun g => by simp [mean_conv, add_assoc]

end Glaze.Game.Generated.Pick
