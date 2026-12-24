import Rime.Proof.Lemmas.Gaussian.HintDefs2
open Rime.Lemmas.Hints

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hints (delta r0)

theorem r0_two_3840 : r0 2 3840 ≤ (2 : ℝ) ^ (-(98.5 : ℝ)) := by
  have h := r0_two_le
  have e : r0 2 3840 = (3840 / 2816 : ℝ) * r0 2 2816 := by
    unfold r0; push_cast; ring
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1.9 : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hp : 0 ≤ r0 2 2816 := r0_nonneg (by norm_num) _
  have hq : (0 : ℝ) < (2 : ℝ) ^ (-(100.4 : ℝ)) := by positivity
  calc r0 2 3840 = (3840 / 2816 : ℝ) * r0 2 2816 := e
    _ ≤ 2 * (2 : ℝ) ^ (-(100.4 : ℝ)) := by nlinarith
    _ ≤ (2 : ℝ) ^ (1.9 : ℝ) * (2 : ℝ) ^ (-(100.4 : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (-(98.5 : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; norm_num

theorem widths_of {p h a : ℝ} (hp : 0 < p) (hh : 0 < h) (ha : 0 < a) (hinv : 1 / a ^ 2 = 1 / p ^ 2 + 1 / h ^ 2)
    (h4 : 4 ≤ p ^ 2 - a ^ 2) : H3d.Widths p h a (√(p ^ 2 - a ^ 2)) ∧ 2 ≤ √(p ^ 2 - a ^ 2) := by
  have h2 : (2 : ℝ) ≤ √(p ^ 2 - a ^ 2) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h4
  exact ⟨⟨hp, hh, ha, by linarith, hinv, Real.sq_sqrt (by linarith)⟩, h2⟩

theorem smul_mono_left {X : Type} [MeasurableSpace X] (μ : Measure X) {c d : ℝ≥0∞} (hcd : c ≤ d) :
    c • μ ≤ d • μ :=
  Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]; gcongr

theorem oneHint_holds : OneHint := by
  intro ι G _ _ _ _ _ _ Ab p h a hN hw
  have W : ∀ i, H3d.Widths (p i) (h i) (a i) (smOf p a i) := fun i =>
    (widths_of (hw i).1 (hw i).2.1 (hw i).2.2.1 (hw i).2.2.2.1 (hw i).2.2.2.2).1
  have hsm : ∀ i, (2 : ℝ) ≤ smOf p a i := fun i =>
    (widths_of (hw i).1 (hw i).2.1 (hw i).2.2.1 (hw i).2.2.2.1 (hw i).2.2.2.2).2
  have hmain := H3d.H3_real Ab W (by norm_num : (1 : ℝ) ≤ 2) hsm
  have hr : r0 2 (Fintype.card ι) ≤ (2 : ℝ) ^ (-(98.5 : ℝ)) :=
    (r0_mono (by norm_num) hN).trans r0_two_3840
  have hF : ENNReal.ofReal (Real.exp (r0 2 (Fintype.card ι))) ≤ ENNReal.ofReal (Real.exp ((2 : ℝ) ^ (-(98.5 : ℝ)))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hr)
  refine ⟨hmain.1.trans (smul_mono_left _ hF), hmain.2.trans (smul_mono_left _ hF), ?_⟩
  exact H3d.map_ideal Ab (H3.unif G) h a fun i => (W i).sm_pos

end Rime.Lemmas.GaussianHints
