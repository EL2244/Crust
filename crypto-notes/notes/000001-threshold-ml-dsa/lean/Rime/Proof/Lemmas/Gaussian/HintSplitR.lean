import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints

theorem split_real {α : Type} {f : α → ℝ} {A : ℝ} {Z : ℝ≥0∞} (hf : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hZ : Z ≠ ∞)
    (h : ∑' x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal A * Z) : Summable f ∧ ∑' x, f x ≤ A * Z.toReal := by
  have hne : ∑' x, ENNReal.ofReal (f x) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) h
  have hs : Summable f := (ENNReal.summable_toReal hne).congr fun x => ENNReal.toReal_ofReal (hf x)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (tsum_nonneg hf)] at this

theorem split_delta {α : Type} (q u F1 T : α → ℝ) {d0 A1 A2 : ℝ} (hq : ∀ x, 0 ≤ q x) (hu0 : ∀ x, 0 ≤ u x)
    (hu1 : ∀ x, u x ≤ 1) (hF1 : ∀ x, 0 ≤ F1 x) (hT : ∀ x, 0 ≤ T x) (hd0 : 0 ≤ d0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (h1u : ∀ x, 1 - u x ≤ F1 x + d0 * T x) (hZt : ∑' x, ENNReal.ofReal (q x) ≠ ∞)
    (hm1 : ∑' x, ENNReal.ofReal (q x * F1 x) ≤ ENNReal.ofReal A1 * ∑' x, ENNReal.ofReal (q x))
    (hm2 : ∑' x, ENNReal.ofReal (q x * T x) ≤ ENNReal.ofReal A2 * ∑' x, ENNReal.ofReal (q x)) :
    Summable q ∧ Summable (fun x => q x * u x) ∧
      (1 - (A1 + d0 * A2)) * ∑' x, q x ≤ ∑' x, q x * u x ∧ ∑' x, q x * u x ≤ ∑' x, q x ∧
      ∑' x, ENNReal.ofReal (q x) = ENNReal.ofReal (∑' x, q x) := by
  have hsq : Summable q := (ENNReal.summable_toReal hZt).congr fun x => ENNReal.toReal_ofReal (hq x)
  have hZe : ∑' x, ENNReal.ofReal (q x) = ENNReal.ofReal (∑' x, q x) :=
    (ENNReal.ofReal_tsum_of_nonneg hq hsq).symm
  have hZr : (∑' x, ENNReal.ofReal (q x)).toReal = ∑' x, q x := by
    rw [hZe, ENNReal.toReal_ofReal (tsum_nonneg hq)]
  have hsqu : Summable (fun x => q x * u x) :=
    hsq.of_nonneg_of_le (fun x => mul_nonneg (hq x) (hu0 x)) fun x => mul_le_of_le_one_right (hq x) (hu1 x)
  obtain ⟨hs1, h1⟩ := split_real (fun x => mul_nonneg (hq x) (hF1 x)) hA1 hZt hm1
  obtain ⟨hs2, h2⟩ := split_real (fun x => mul_nonneg (hq x) (hT x)) hA2 hZt hm2
  rw [hZr] at h1 h2
  refine ⟨hsq, hsqu, ?_, hsqu.tsum_le_tsum (fun x => mul_le_of_le_one_right (hq x) (hu1 x)) hsq, hZe⟩
  have hpt : ∀ x, q x ≤ q x * u x + (q x * F1 x + d0 * (q x * T x)) := fun x => by
    have := mul_le_mul_of_nonneg_left (h1u x) (hq x); nlinarith
  have hsum := hsq.tsum_le_tsum hpt (hsqu.add (hs1.add (hs2.mul_left d0)))
  rw [hsqu.tsum_add (hs1.add (hs2.mul_left d0)), hs1.tsum_add (hs2.mul_left d0), tsum_mul_left] at hsum
  nlinarith

end Rime.Lemmas.GaussianHints
