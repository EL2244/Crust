import Graupel.Proof.GLawGVGPlan
import Graupel.Proof.HeadFourSplit
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real Mldsa.LawG.VG
open Mldsa.LawG.VG.VgplanP (mask_gap)
namespace Four

theorem masks_apart (y : ℤ) (i j : Fin (2 ^ signingPlan.maskBits))
    (e : y - signingPlan.maskOf i - signingPlan.offset ≡ y - signingPlan.maskOf j - signingPlan.offset [ZMOD P4]) : i = j := by
  have d : (349707832321 : ℤ) ∣ y - planMask j - signingPlan.offset - (y - planMask i - signingPlan.offset) := Int.modEq_iff_dvd.1 e
  have t : P4 = 349707832321 := tt_eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := mask_gap h j.2; omega
  · exact h
  · have := mask_gap h i.2; omega
theorem masks_card : (#(univ : Finset (Fin (2 ^ signingPlan.maskBits))) : ℝ) = 4096 := by
  rw [card_univ, Fintype.card_fin]; show ((2 ^ 12 : ℕ) : ℝ) = _; norm_num

theorem squares_le {t : ℕ} {D : ℤ → ℝ} (pos : ∀ a, 0 ≤ D a) (one : ∑ b ∈ range t, D b = 1) :
    ∑ b ∈ range t, D b ^ 2 ≤ 1 :=
  (sum_sq_le_sq_sum_of_nonneg (s := range t) (f := fun b : ℕ => D b) fun b _ => pos b).trans_eq (by rw [one, one_pow])

theorem chars_masks (k : ℕ) (y : ℤ) :
    ∑ l : Fin (2 ^ signingPlan.maskBits), cis (-(angleOf k * (y - signingPlan.maskOf l - signingPlan.offset : ℤ))) =
      4096 * (maskTransform (angleOf k) * cis (angleOf k * signingPlan.offset) * cis (-(angleOf k * y))) := by
  have card : (Fintype.card (Fin (2 ^ signingPlan.maskBits)) : ℂ) = 4096 := by
    rw [Fintype.card_fin]; show ((2 ^ 12 : ℕ) : ℂ) = _; norm_num
  rw [maskTransform, uniformMean, card, mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by norm_num), sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [← cis_add, ← cis_add]; congr 1; push_cast; ring
theorem low_eval (y : ℤ) :
    lowBand.eval P4 (fun _ => 1) y = ∑ k ∈ range 1770, 2 * (valueTransform (k + 1) * cis (-(angleOf (k + 1) * y))).re := by
  rw [Band.eval, ← Fin.sum_univ_eq_sum_range fun k => 2 * (valueTransform (k + 1) * cis (-(angleOf (k + 1) * y))).re]
  refine sum_congr rfl fun k _ => ?_
  have e : Complex.exp (Complex.I * (2 * π * lowBand.freq k / P4 * (y : ℝ))) = cis (angleOf (k + 1) * y) := by
    rw [cis, angleOf, show lowBand.freq k = k.val + 1 from rfl]; push_cast; rfl
  rw [e, ← conj_cis, ← Complex.conj_re (valueTransform _ * _), map_mul, Complex.conj_conj, mul_one,
    show lowBand.coeff k = 2 * (starRingEnd ℂ) (valueTransform (k.val + 1)) from rfl, mul_assoc]
  simp
end Four
open Graupel.Proof.Head.Four

theorem band_of : Parts → Split → Cover → Band := by
  rintro ⟨law, per, pos, one, coef⟩ split cover y
  have h := split coinLaw _ univ (fun l : Fin (2 ^ signingPlan.maskBits) => y - signingPlan.maskOf l - signingPlan.offset) _ per
    (fun i _ j _ => masks_apart y i j) cover
  have e (k : ℕ) : 2 * (hat coinLaw k * smoothingTransform (angleOf k) * (4096 * (maskTransform (angleOf k) * cis (angleOf k * signingPlan.offset) *
      cis (-(angleOf k * y))))).re = 4096 * (2 * (valueTransform k * cis (-(angleOf k * y))).re) := by
    rw [coef, valueTransform, mul_left_comm _ (4096 : ℂ), ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
    simp only [mul_assoc]; ring
  rw [masks_card, hat_zero, one, Complex.ofReal_re, show √4096 = 64 from sqrt_eq_iff_mul_self_eq_of_pos (by norm_num) |>.2
    (by norm_num)] at h
  simp only [chars_masks, e, ← mul_sum, ← law] at h
  rw [mul_sum, ← low_eval] at h
  have root : √(∑ b ∈ range P4, coinLaw b ^ 2) ≤ 1 := sqrt_le_one.2 (squares_le pos one)
  have t : (P4 : ℝ) = 349707832321 := by rw [tt_eq]; norm_num
  rw [← mul_sum, t]
  rw [t] at h
  generalize ∑ l : Fin (2 ^ signingPlan.maskBits), noiseChance (y - signingPlan.maskOf l - signingPlan.offset) = s at h ⊢
  generalize lowBand.eval P4 (fun _ => 1) y = z at h ⊢
  generalize √(∑ b ∈ range P4, coinLaw b ^ 2) = r at h root
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]
end Graupel.Proof.Head
