import Rime.Proof.Lemmas.Gaussian.HintSplitR
import Rime.Proof.Lemmas.Hybrids.Defs
import Rime.Proof.Lemmas.Renyi.Resp

open scoped ENNReal BigOperators
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (wP SR)
open Rime.Lemmas.Renyi.Resp (Psi Psi_nonneg)

theorem split_exp_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-(2 * t)) ≤ 1 - t := by
  have h := Real.add_one_le_exp (2 * t)
  have hp : 0 < Real.exp (2 * t) := Real.exp_pos _
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hp]
  nlinarith

theorem split_wP_apply {α : Type} [Inhabited α] (f : α → ℝ≥0∞) (h0 : ∑' x, f x ≠ 0) (h1 : ∑' x, f x ≠ ∞)
    (x : α) : wP f x = f x * (∑' x, f x)⁻¹ := by
  unfold wP; rw [dif_pos ⟨h0, h1⟩]; exact PMF.normalize_apply h0 h1 x

theorem split_term {a c q u Zq Zu : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 ≤ q) (hu : 0 ≤ u) (hZq : 0 < Zq)
    (hZu : 0 < Zu) :
    (ENNReal.ofReal (c * q * u) * (ENNReal.ofReal (c * Zu))⁻¹) ^ a * (ENNReal.ofReal q * (ENNReal.ofReal Zq)⁻¹) ^ (1 - a)
      = ENNReal.ofReal (q / Zq * (u / (Zu / Zq)) ^ a) := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos hZq]
  have e : c * q * u / (c * Zu) = q / Zq * (u / (Zu / Zq)) := by field_simp
  rw [e]
  rcases hq.lt_or_eq with hq | hq
  · have hB : 0 < q / Zq := div_pos hq hZq
    have hw : 0 ≤ u / (Zu / Zq) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le, ENNReal.ofReal_rpow_of_pos hB,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hB.le hw]
    rw [mul_right_comm, ← Real.rpow_add hB, show a + (1 - a) = 1 by ring, Real.rpow_one]
  · subst hq
    simp [ENNReal.zero_rpow_of_pos ha]

theorem split_R {α : Type} [Inhabited α] (q u F1 F2 T : α → ℝ) {a c d0 δb A1 A2 A3 A4 : ℝ}
    (hq : ∀ x, 0 ≤ q x) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (hF1 : ∀ x, 0 ≤ F1 x) (hF2 : ∀ x, 0 ≤ F2 x)
    (hT : ∀ x, 0 ≤ T x) (hc : 0 < c) (hd0 : 0 ≤ d0) (ha : 2 ≤ a)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    (h1u : ∀ x, 1 - u x ≤ F1 x + d0 * T x) (hPsi : ∀ x, Psi a (u x) ≤ F2 x + a ^ 2 * d0 ^ 2 / 2 * T x ^ 2)
    (hZ0 : ∑' x, ENNReal.ofReal (q x) ≠ 0) (hZt : ∑' x, ENNReal.ofReal (q x) ≠ ∞)
    (hm1 : ∑' x, ENNReal.ofReal (q x * F1 x) ≤ ENNReal.ofReal A1 * ∑' x, ENNReal.ofReal (q x))
    (hm2 : ∑' x, ENNReal.ofReal (q x * T x) ≤ ENNReal.ofReal A2 * ∑' x, ENNReal.ofReal (q x))
    (hm3 : ∑' x, ENNReal.ofReal (q x * F2 x) ≤ ENNReal.ofReal A3 * ∑' x, ENNReal.ofReal (q x))
    (hm4 : ∑' x, ENNReal.ofReal (q x * T x ^ 2) ≤ ENNReal.ofReal A4 * ∑' x, ENNReal.ofReal (q x))
    (hδ : A1 + d0 * A2 ≤ δb) (hδ2 : δb ≤ 1 / 2) :
    SR a (wP fun x => ENNReal.ofReal (c * q x * u x)) (wP fun x => ENNReal.ofReal (q x)) ≤
        1 + ENNReal.ofReal (Real.exp (2 * a * δb) * (A3 + a ^ 2 * d0 ^ 2 / 2 * A4)) ∧
      ∑' x, ENNReal.ofReal (c * q x * u x) ≠ 0 := by
  obtain ⟨hsq, hsqu, hlo, hhi, hZe⟩ :=
    split_delta q u F1 T hq hu0 hu1 hF1 hT hd0 hA1 hA2 h1u hZt hm1 hm2
  have hZr : (∑' x, ENNReal.ofReal (q x)).toReal = ∑' x, q x := by
    rw [hZe, ENNReal.toReal_ofReal (tsum_nonneg hq)]
  obtain ⟨hs3, h3⟩ := split_real (fun x => mul_nonneg (hq x) (hF2 x)) hA3 hZt hm3
  obtain ⟨hs4, h4⟩ := split_real (fun x => mul_nonneg (hq x) (sq_nonneg (T x))) hA4 hZt hm4
  rw [hZr] at h3 h4
  set Zq := ∑' x, q x with hZqd
  set Zu := ∑' x, q x * u x with hZud
  have hZq : 0 < Zq := by
    rcases (tsum_nonneg hq).lt_or_eq with h | h
    · exact h
    · exfalso; apply hZ0; rw [hZe, hZqd, ← h, ENNReal.ofReal_zero]
  have hδ0 : 0 ≤ δb := le_trans (by positivity) hδ
  have hm : 1 - δb ≤ Zu / Zq := by
    rw [le_div_iff₀ hZq]; nlinarith
  have hm1' : Zu / Zq ≤ 1 := (div_le_one hZq).mpr hhi
  have hZu : 0 < Zu := by
    have : 0 < Zu / Zq := by linarith
    exact (div_pos_iff_of_pos_right hZq).mp this
  set m := Zu / Zq with hmd
  have hmpos : 0 < m := by linarith
  have hsp : Summable fun x => c * q x * u x := by
    simpa [mul_assoc] using hsqu.mul_left c
  have hZp : ∑' x, ENNReal.ofReal (c * q x * u x) = ENNReal.ofReal (c * Zu) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by have := hq x; have := hu0 x; positivity) hsp,
      hZud, ← tsum_mul_left]
    simp only [mul_assoc]
  have hZp0 : ENNReal.ofReal (c * Zu) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine ⟨?_, hZp ▸ hZp0⟩
  unfold SR
  simp only [split_wP_apply _ (hZp ▸ hZp0) (hZp ▸ ENNReal.ofReal_ne_top), split_wP_apply _ hZ0 hZt]
  rw [hZp, hZe]
  rw [tsum_congr fun x => split_term (by linarith) hc (hq x) (hu0 x) hZq hZu]
  have hua : ∀ x, u x ^ a ≤ 1 := fun x => Real.rpow_le_one (hu0 x) (hu1 x) (by linarith)
  have hsa : Summable fun x => q x * u x ^ a :=
    hsq.of_nonneg_of_le (fun x => mul_nonneg (hq x) (Real.rpow_nonneg (hu0 x) _))
      fun x => mul_le_of_le_one_right (hq x) (hua x)
  have hterm : ∀ x, q x / Zq * (u x / (Zu / Zq)) ^ a = (q x * u x ^ a) * (Zq * m ^ a)⁻¹ := fun x => by
    show q x / Zq * (u x / m) ^ a = _
    rw [Real.div_rpow (hu0 x) hmpos.le]; field_simp
  simp_rw [hterm]
  have hs5 : Summable fun x => q x * u x ^ a * (Zq * m ^ a)⁻¹ := hsa.mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by
      have := hq x; have := Real.rpow_nonneg (hu0 x) a; positivity) hs5, tsum_mul_right]
  have hPsiS : Summable fun x => q x * Psi a (u x) := by
    have : (fun x => q x * Psi a (u x)) = fun x => q x * u x ^ a - ((1 - a) * q x + a * (q x * u x)) := by
      funext x; unfold Psi; ring
    rw [this]; exact hsa.sub ((hsq.mul_left _).add (hsqu.mul_left _))
  have hid : ∑' x, q x * u x ^ a = ∑' x, q x * Psi a (u x) + ((1 - a) * Zq + a * Zu) := by
    have : (fun x => q x * u x ^ a) = fun x => q x * Psi a (u x) + ((1 - a) * q x + a * (q x * u x)) := by
      funext x; unfold Psi; ring
    rw [this, hPsiS.tsum_add ((hsq.mul_left _).add (hsqu.mul_left _)),
      (hsq.mul_left _).tsum_add (hsqu.mul_left _), tsum_mul_left, tsum_mul_left]
  have hPsiB : ∑' x, q x * Psi a (u x) ≤ (A3 + a ^ 2 * d0 ^ 2 / 2 * A4) * Zq := by
    have hle := hPsiS.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hPsi x) (hq x))
      (by simpa [mul_add, mul_assoc, mul_left_comm] using hs3.add (hs4.mul_left (a ^ 2 * d0 ^ 2 / 2)))
    have e : (fun x => q x * (F2 x + a ^ 2 * d0 ^ 2 / 2 * T x ^ 2)) =
        fun x => q x * F2 x + a ^ 2 * d0 ^ 2 / 2 * (q x * T x ^ 2) := by funext x; ring
    rw [e, hs3.tsum_add (hs4.mul_left _), tsum_mul_left] at hle
    have : 0 ≤ a ^ 2 * d0 ^ 2 / 2 := by positivity
    nlinarith
  have hPsi0 : 0 ≤ ∑' x, q x * Psi a (u x) :=
    tsum_nonneg fun x => mul_nonneg (hq x) (Psi_nonneg (by linarith) (hu0 x))
  set P := ∑' x, q x * Psi a (u x)
  set K := A3 + a ^ 2 * d0 ^ 2 / 2 * A4
  have hbern : 1 + a * (m - 1) ≤ m ^ a := by
    have := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ m - 1 by linarith) (show (1 : ℝ) ≤ a by linarith)
    rwa [show 1 + (m - 1) = m by ring] at this
  have hma : Real.exp (-(2 * a * δb)) ≤ m ^ a := by
    have h1 : Real.exp (-(2 * δb)) ≤ m := (split_exp_le hδ0 hδ2).trans hm
    calc Real.exp (-(2 * a * δb)) = Real.exp (-(2 * δb)) ^ a := by
          rw [← Real.exp_mul]; ring_nf
      _ ≤ m ^ a := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by linarith)
  have hmapos : 0 < m ^ a := Real.rpow_pos_of_pos hmpos a
  have hZu' : Zu = m * Zq := by rw [hmd]; field_simp
  rw [hid, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hE : Real.exp (2 * a * δb) * m ^ a ≥ 1 := by
    have := mul_le_mul_of_nonneg_left hma (Real.exp_pos (2 * a * δb)).le
    rwa [← Real.exp_add, show 2 * a * δb + -(2 * a * δb) = 0 by ring, Real.exp_zero] at this
  rw [hZu', mul_inv, ← mul_assoc]
  have hK : P ≤ K * Zq := hPsiB
  rw [show (P + ((1 - a) * Zq + a * (m * Zq))) * Zq⁻¹ = P / Zq + (1 + a * (m - 1)) by field_simp; ring]
  have hPq : P / Zq ≤ K := (div_le_iff₀ hZq).mpr hK
  have hPq0 : 0 ≤ P / Zq := div_nonneg hPsi0 hZq.le
  rw [add_mul]
  have h1 : (1 + a * (m - 1)) * (m ^ a)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hmapos]; exact hbern
  have h2 : P / Zq * (m ^ a)⁻¹ ≤ Real.exp (2 * a * δb) * K := by
    rw [← div_eq_mul_inv, div_le_iff₀ hmapos]
    nlinarith [Real.exp_pos (2 * a * δb)]
  linarith

end Rime.Lemmas.GaussianHints
