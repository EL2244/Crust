import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hybrids.GResp
open Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (DG wP cond SR nsq rho Nd NdV coin)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus gPlus kappa dF psiF Psi)

theorem splitFlag {P : PMF Bool} {ab M y a : ℝ} (hP : P true = ENNReal.ofReal ab) (h0 : 0 ≤ ab) (h1 : ab ≤ 1)
    (hM : 1 < M) (ha : 2 ≤ a) (hy : |M * ab - 1| ≤ y) :
    SR a P (coin (ENNReal.ofReal (1 / M))) ≤
      1 + ENNReal.ofReal (a ^ 2 * Real.exp (a * (y * max 1 (1 / (M - 1)))) * y ^ 2 / (2 * (M - 1))) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hy0 : 0 ≤ y := (abs_nonneg _).trans hy
  set y' := y * max 1 (1 / (M - 1)) with hy'
  have hyy : y ≤ y' := le_mul_of_one_le_right hy0 (le_max_left _ _)
  have hyy2 : y / (M - 1) ≤ y' := by
    rw [hy', div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hy0
  have hPf : P false = ENNReal.ofReal (1 - ab) := by
    have h := P.tsum_coe
    rw [tsum_bool, hP] at h
    rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, ← h, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have hq1 : ENNReal.ofReal (1 / M) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by rw [div_le_one hM0]; linarith)
  have hQt : coin (ENNReal.ofReal (1 / M)) true = ENNReal.ofReal (1 / M) := by
    rw [coin_true]; exact min_eq_left hq1
  have hQf : coin (ENNReal.ofReal (1 / M)) false = ENNReal.ofReal (1 - 1 / M) := by
    rw [coin_false, min_eq_left hq1, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  have hq1p : 0 < 1 / M := by positivity
  have hq0p : 0 < 1 - 1 / M := by rw [sub_pos, div_lt_one hM0]; exact hM
  have hab1 : 0 ≤ 1 - ab := sub_nonneg.2 h1
  unfold SR
  rw [tsum_bool, hP, hPf, hQt, hQf, ENNReal.ofReal_rpow_of_nonneg h0 ha0, ENNReal.ofReal_rpow_of_pos hq1p,
    ENNReal.ofReal_rpow_of_nonneg hab1 ha0, ENNReal.ofReal_rpow_of_pos hq0p,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set q0 := 1 - 1 / M with hq0
  set L1 := M * ab with hL1
  set L0 := (1 - ab) / q0 with hL0
  have e1 : ab ^ a * (1 / M) ^ (1 - a) = 1 / M * L1 ^ a := by
    rw [Real.rpow_sub hq1p, Real.rpow_one, hL1, Real.mul_rpow hM0.le h0, Real.div_rpow zero_le_one hM0.le,
      Real.one_rpow]
    have : 0 < M ^ a := Real.rpow_pos_of_pos hM0 a
    field_simp
  have e0 : (1 - ab) ^ a * q0 ^ (1 - a) = q0 * L0 ^ a := by
    rw [Real.rpow_sub hq0p, Real.rpow_one, hL0, Real.div_rpow hab1 hq0p.le]
    have : 0 < q0 ^ a := Real.rpow_pos_of_pos hq0p a
    field_simp
  have hL1n : 0 ≤ L1 := by positivity
  have hL0n : 0 ≤ L0 := div_nonneg hab1 hq0p.le
  have eP : ∀ L : ℝ, L ^ a = Psi a L + 1 + a * (L - 1) := fun L => by unfold Psi; ring
  rw [e1, e0, eP L1, eP L0]
  have hd1 : |L1 - 1| ≤ y' := hy.trans hyy
  have hd0e : L0 - 1 = (1 - M * ab) / (M - 1) := by
    rw [hL0, hq0]; field_simp; ring
  have hd0 : |L0 - 1| ≤ y' := by
    rw [hd0e, abs_div, abs_of_pos hM1, abs_sub_comm]
    exact (div_le_div_of_nonneg_right hy hM1.le).trans hyy2
  have hE : ∀ L : ℝ, 0 ≤ L → |L - 1| ≤ y' → Psi a L ≤ a ^ 2 * Real.exp (a * y') * (L - 1) ^ 2 / 2 := by
    intro L hL hd
    refine (Renyi.Resp.Psi_le_of_abs_le ha0 hL le_rfl).trans ?_
    rw [sq_abs]
    have : Real.exp (a * |L - 1|) ≤ Real.exp (a * y') :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd ha0)
    have := sq_nonneg (L - 1)
    gcongr
  have hP1 := hE L1 hL1n hd1
  have hP0 := hE L0 hL0n hd0
  have hsum : 1 / M * (L1 - 1) ^ 2 + q0 * (L0 - 1) ^ 2 = (M * ab - 1) ^ 2 / (M - 1) := by
    rw [hd0e, hL1, hq0]; field_simp; ring
  have hsq : (M * ab - 1) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hK : 0 ≤ a ^ 2 * Real.exp (a * y') / 2 := by positivity
  have hmean : 1 / M * L1 + q0 * L0 = 1 := by rw [hL1, hL0, hq0]; field_simp; ring
  calc q0 * (Psi a L0 + 1 + a * (L0 - 1)) + 1 / M * (Psi a L1 + 1 + a * (L1 - 1))
      = 1 + (1 / M * Psi a L1 + q0 * Psi a L0) + a * (1 / M * L1 + q0 * L0 - 1) := by rw [hq0]; ring
    _ = 1 + (1 / M * Psi a L1 + q0 * Psi a L0) := by rw [hmean]; ring
    _ ≤ 1 + (1 / M * (a ^ 2 * Real.exp (a * y') * (L1 - 1) ^ 2 / 2) +
          q0 * (a ^ 2 * Real.exp (a * y') * (L0 - 1) ^ 2 / 2)) := by gcongr
    _ = 1 + a ^ 2 * Real.exp (a * y') / 2 * ((M * ab - 1) ^ 2 / (M - 1)) := by rw [← hsum]; ring
    _ ≤ 1 + a ^ 2 * Real.exp (a * y') / 2 * (y ^ 2 / (M - 1)) := by gcongr
    _ = 1 + a ^ 2 * Real.exp (a * y') * y ^ 2 / (2 * (M - 1)) := by field_simp

end Rime.Lemmas.GaussianHints
