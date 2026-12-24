import Rime.Estimates.Proof.GridPost
import Rime.Estimates.Proof.GridSum
open Common Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Classical Real
open Finset (univ)
open scoped ENNReal
variable {n i vp : ℕ} {U : Fin n → ℕ}

theorem widths_cancel {a b c T kW kV R tL tW tV : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) (hW : 0 ≤ kW)
    (hR : 0 ≤ R) (hL : 0 < tL) (hV : 0 < tV) (h1 : kW * tL ≤ b * T) (h2 : kW * (b * a / c * T) ≤ tW)
    (h3 : kV * (c * T) ≤ tV) : a * T * (kW ^ 2 * kV * (R / tV)) ≤ R / tL * tW := by
  have e1 : kV / tV ≤ 1 / (c * T) := by rw [div_le_div_iff₀ hV (by positivity), one_mul]; exact h3
  have e2 : kW / (b * T) ≤ 1 / tL := by rw [div_le_div_iff₀ (by positivity) hL, one_mul]; exact h1
  calc _ = a * T * kW ^ 2 * R * (kV / tV) := by field_simp
    _ ≤ a * T * kW ^ 2 * R * (1 / (c * T)) := by gcongr
    _ = R * (kW / (b * T)) * (kW * (b * a / c * T)) := by field_simp
    _ ≤ R * (1 / tL) * tW := by gcongr
    _ = _ := by field_simp

theorem grid_sum {v g : ℝ} (hg : 0 < g) (hgv : g < v) (mu : ℝ) (s : ℤ) :
    ENNReal.ofReal (√g * √(2 * π)) * (keep (4096 * (v - g) * g / v) ^ 2 * keep v * gauss √v mu s) ≤
      ∑' e : ℤ, gauss √(4096 * (v - g)) 0 e * .ofReal (rho √g (s - e / 64 - mu)) := by
  have hv : 0 < v := hg.trans hgv
  have hL : 0 < 4096 * (v - g) := by linarith
  have hD : g + (1 / 64) ^ 2 * (4096 * (v - g)) = v := by ring
  generalize 4096 * (v - g) = L at hL hD ⊢
  have hW : 0 < L * g / v := by positivity
  have hWL : L * g / v ≤ L := by rw [div_le_iff₀ hv]; gcongr
  have tL := theta_pos (sqrt_pos.2 hL) 0
  have tV := theta_pos (sqrt_pos.2 hv) mu
  have hR := rho_pos √v (s - mu)
  have hj (e : ℤ) : gauss √L 0 e * .ofReal (rho √g (s - e / 64 - mu)) =
      .ofReal (rho √v (s - mu) / theta √L 0 * rho √(L * g / v) (e - 1 / 64 * L * (s - mu) / v)) := by
    have := join hL hg (1 / 64) (s - mu) e
    rw [hD] at this
    rw [gauss_apply (sqrt_pos.2 hL).ne', ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) tL).le, sub_zero,
      show (s : ℝ) - e / 64 - mu = s - mu - 1 / 64 * e by ring, div_mul_eq_mul_div, this, div_mul_eq_mul_div (rho _ _)]
  simp only [hj]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun e => (mul_pos (div_pos hR tL) (rho_pos _ _)).le)
    ((summable_rho (sqrt_pos.2 hW) _).mul_left _), tsum_mul_left]
  have h1 := keep_theta_le hW hWL 0
  have h2 := keep_le_theta hW le_rfl (1 / 64 * L * (s - mu) / v)
  have h3 := keep_le_theta hv le_rfl mu
  have tW := theta_pos (sqrt_pos.2 hW) (1 / 64 * L * (s - mu) / v)
  change _ ≤ ENNReal.ofReal (_ * theta _ _)
  unfold keep at h1 h2 h3 ⊢
  generalize 1 - delta √(L * g / v) = kW at h1 h2 ⊢
  generalize 1 - delta √v = kV at h3 ⊢
  rcases le_total kW 0 with hk | hk
  · simp [ENNReal.ofReal_of_nonpos hk]
  rcases le_total kV 0 with hk' | hk'
  · simp [ENNReal.ofReal_of_nonpos hk']
  have hπ : 0 < √(2 * π) := by positivity
  rw [← ENNReal.ofReal_mul hk, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1 h2
  rw [← ENNReal.ofReal_mul hk', ENNReal.ofReal_le_ofReal_iff tV.le] at h3
  rw [gauss_apply (sqrt_pos.2 hv).ne', ← ENNReal.ofReal_pow hk, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (widths_cancel (sqrt_pos.2 hg) (sqrt_pos.2 hL) (sqrt_pos.2 hv) hπ hk hR.le tL tV h1 ?_ h3)
  rwa [← sqrt_mul hL.le, ← sqrt_div (by positivity)]

theorem weight_at (e s : ℤ) (y : Fin n → ℤ) : weight i vp U e (y, s - e / 64) =
    (joint i vp U).map (·.1) y * .ofReal (rho √(gap i vp U) (s - e / 64 - centre i vp U y)) := by
  have h1 : (((e : ZMod 64).val : ℕ) : ℝ) = ((e % 64 : ℤ) : ℝ) := by exact_mod_cast ZMod.val_intCast (n := 64) e
  have h2 : ((e % 64 : ℤ) : ℝ) + 64 * ((e / 64 : ℤ) : ℝ) = e := by exact_mod_cast Int.emod_add_mul_ediv e 64
  unfold weight
  congr 3
  rw [h1, Int.cast_sub]
  linarith

theorem covers_one (h : Facts i vp U) (x : (Fin n → ℤ) × ℤ) :
    .ofReal (1 - loss i vp U) * joint i vp U x ≤ mapped i vp U x := by
  obtain ⟨y, s⟩ := x
  have hB : ENNReal.ofReal (√(gap i vp U) * √(2 * π)) ≠ 0 := by
    have := h.gap_pos
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hk := keep_loss (i := i) (vp := vp) (U := U)
  have hz := sum_weight h
  have hg := grid_sum h.gap_pos h.gap_lt (centre i vp U y) s
  dsimp only at hk hz
  rw [mapped_apply, posterior h, left_cast]
  refine (ENNReal.mul_le_mul_iff_right hB ENNReal.ofReal_ne_top).1 ?_
  have hs (e : ℤ) := ((ENNReal.le_div_iff_mul_le (.inr hB) (.inr ENNReal.ofReal_ne_top)).2 (hz e))
  generalize ENNReal.ofReal (√(gap i vp U) * √(2 * π)) = B at hs hg ⊢
  generalize keep (4096 * (post i vp U - gap i vp U) * gap i vp U / post i vp U) = kW at hk hg
  generalize keep (post i vp U) = kV at hk hg hs
  generalize keep (gap i vp U + vp / 256 - post i vp U) = k1 at hk hs
  generalize keep (least U / (least U + 1)) = k2 at hk hs
  generalize keep (least U / 2) ^ (2 * n) = k3 at hk hs
  calc _ ≤ B * (kW ^ 2 * kV ^ 3 * k1 * k2 * k3 * ((joint i vp U).map (·.1) y * gauss √(post i vp U) (centre i vp U y) s)) := by
        gcongr
    _ = kV ^ 2 * k1 * k2 * k3 * (joint i vp U).map (·.1) y * (B * (kW ^ 2 * kV * gauss √(post i vp U) (centre i vp U y) s)) := by
        ring
    _ ≤ kV ^ 2 * k1 * k2 * k3 * (joint i vp U).map (·.1) y * ∑' e : ℤ, gauss √(4096 * (post i vp U - gap i vp U)) 0 e *
          .ofReal (rho √(gap i vp U) (s - e / 64 - centre i vp U y)) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [step_apply h, weight_at]
        calc _ ≤ B / tsum (weight i vp U e) * (joint i vp U).map (·.1) y * _ := by gcongr; exact hs e
          _ = _ := by rw [div_eq_mul_inv]; ring
end Rime.Estimates.Grid
