import LowerBounds.Reject.Checked.Statement
import LowerBounds.Reject.Gauss.Proof.Tail
/-! # The weight on the tail, with inverse moments of higher order -/
noncomputable section
namespace LowerBounds.Reject.Checked
open MeasureTheory ProbabilityTheory Real Set LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

theorem depth_pos (m : ℕ) {K : ℝ} (hK : 0 < K) : 0 < depth m K := by unfold depth; positivity

theorem depth_pow (k : ℕ) {K : ℝ} (hK : 0 < K) :
    depth (k + 2) K ^ (k + 2) = K ^ k * (K ^ 2 + (k + 2) * K ^ 2 / (K ^ 2 + (k + 2))) := by
  rw [depth, mul_pow, one_div, rpow_inv_natCast_pow (by positivity) (by omega)]
  push_cast; field_simp; ring

theorem tail_inv (k : ℕ) {K : ℝ} (hK : 0 < K) :
    ∫⁻ y in Ioi K, ENNReal.ofReal (1 / y ^ (k + 1)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (phi K / depth (k + 2) K ^ (k + 2)) := by
  set c := (k + 2) * K ^ 2 / (K ^ 2 + (k + 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ y ∈ Ioi K, 1 / y ^ (k + 1) ≤ y * (1 / (y ^ k * (y ^ 2 + c))) -
      -(k * (y ^ 2 + c) + 2 * y ^ 2) / (y ^ (k + 1) * (y ^ 2 + c) ^ 2) := fun y hy => by
    have hy1 : K < y := hy
    have hy0 : 0 < y := hK.trans hy
    have e : y * (1 / (y ^ k * (y ^ 2 + c))) - -(k * (y ^ 2 + c) + 2 * y ^ 2) / (y ^ (k + 1) * (y ^ 2 + c) ^ 2) -
        1 / y ^ (k + 1) = ((k + 2 - c) * y ^ 2 + k * c - c ^ 2) / (y ^ (k + 1) * (y ^ 2 + c) ^ 2) := by
      field_simp; ring
    have h1 : (k + 2 - c) = (k + 2) ^ 2 / (K ^ 2 + (k + 2)) := by rw [hc]; field_simp; ring
    have h2 : c ^ 2 ≤ (k + 2 - c) * K ^ 2 := by
      have : (k + 2 - c) * K ^ 2 - c ^ 2 = (k + 2) ^ 3 * K ^ 2 / (K ^ 2 + (k + 2)) ^ 2 := by
        rw [hc]; field_simp; ring
      have h0 : 0 ≤ ((k : ℝ) + 2) ^ 3 * K ^ 2 / (K ^ 2 + (k + 2)) ^ 2 := by positivity
      linarith
    have h3 : (k + 2 - c) * K ^ 2 ≤ (k + 2 - c) * y ^ 2 := by rw [h1]; gcongr
    have h4 : 0 ≤ ((k + 2 - c) * y ^ 2 + k * c - c ^ 2) / (y ^ (k + 1) * (y ^ 2 + c) ^ 2) :=
      div_nonneg (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc0]) (by positivity)
    linarith
  have := tail_eq (K := K) (fun y => 1 / (y ^ k * (y ^ 2 + c)))
    (fun y => -(k * (y ^ 2 + c) + 2 * y ^ 2) / (y ^ (k + 1) * (y ^ 2 + c) ^ 2)) (fun y hy => ?_) (by fun_prop)
    (fun y hy => le_trans (by have : 0 < y := hK.trans hy; positivity) (key y hy)) (fun y hy => ?_)
  · rw [depth_pow k hK, ← hc, div_eq_mul_one_div, mul_comm, ← this]
    exact setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal (key y hy)
  · have hy0 : 0 < y := hK.trans_le hy
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + c) (2 * y) y := by simpa using (hasDerivAt_pow 2 y).add_const c
    have h2 := ((hasDerivAt_pow k y).mul h1).inv (by positivity : y ^ k * (y ^ 2 + c) ≠ 0)
    simp only [one_div]
    refine HasDerivAt.congr_deriv h2 ?_
    simp only [Pi.mul_apply]
    cases k with
    | zero => simp; field_simp
    | succ k => simp only [Nat.add_sub_cancel]; field_simp; push_cast; ring
  · have hy0 : 0 < y := by linarith
    refine ⟨by positivity, ?_⟩
    have h1 : 1 ≤ y ^ k * (y ^ 2 + c) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy) (by nlinarith)
    have : 1 / (y ^ k * (y ^ 2 + c)) ≤ 1 := (div_le_one (by positivity)).2 h1
    linarith

theorem weight_exp_order {m : ℕ} (hm : 2 ≤ m) {K χ κ : ℝ} (hK : 0 < K) (hχ : 0 < χ) (hκ : 0 < κ) (hκm : κ ≤ 2 * m) :
    ∫⁻ y, weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (exp (-κ / 2) * (κ / (χ * depth m K)) ^ (κ / 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  set L := depth (k + 2) K with hLd
  have hL : 0 < L := depth_pos _ hK
  have hp := phi_pos K
  set A := exp (-κ / 2) * (κ / (χ * L)) ^ (κ / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set p := κ / (2 * (k + 2 : ℕ)) with hpd
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 hκm
  have h1 : 0 ≤ 1 - p := by linarith
  have pt : ∀ y, weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) ≤ (Ioi K).indicator
      (fun y => ENNReal.ofReal (A * (1 - p) / phi K) * ENNReal.ofReal y +
        ENNReal.ofReal (A * p * L ^ (k + 2) / phi K) * ENNReal.ofReal (1 / y ^ (k + 1))) y := fun y => by
    unfold weight
    by_cases hy : y ∈ Ioi K
    · have hy0 : 0 < y := hK.trans hy
      simp only [indicator_of_mem hy]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 := exp_neg_le_rpow (t := χ * y / 2) (s := κ / 2) (by positivity) (by positivity)
      have e2 : κ / 2 / (χ * y / 2) = κ / (χ * L) * (L / y) := by field_simp
      rw [e2, mul_rpow (by positivity) (by positivity), ← mul_assoc, ← neg_div, ← neg_div, ← hA] at e1
      have e3 := rpow_le_tangent (x := (L / y) ^ (k + 2)) (by positivity) hp0 hp1
      rw [← rpow_natCast, ← rpow_mul (by positivity), show ((k + 2 : ℕ) : ℝ) * p = κ / 2 by rw [hpd]; field_simp,
        rpow_natCast] at e3
      have e4 : exp (-(χ * y) / 2) ≤ A * (1 - p + p * (L / y) ^ (k + 2)) :=
        e1.trans (mul_le_mul_of_nonneg_left e3 hA0)
      calc y / phi K * exp (-(χ * y) / 2) ≤ y / phi K * (A * (1 - p + p * (L / y) ^ (k + 2))) := by gcongr
        _ = _ := by rw [div_pow]; field_simp; ring
    · simp [indicator_of_notMem hy]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_indicator measurableSet_Ioi, lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), tail_one K hK]
  refine (add_le_add_right (mul_le_mul_right (tail_inv k hK) _) _).trans (le_of_eq ?_)
  rw [← hLd, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; ring

end LowerBounds.Reject.Checked
