import Rime.Mldsa87.Proof.Lemmas.Part3TokLin
import Rime.Proof.Lemmas.Hints.Discrete
import Rime.Proof.Lemmas.Hints.Round

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Tokens
open Rime.Lemmas.Binding Rime.Lemmas.Hints Rime.Lemmas.Hints.H3 Rime.Lemmas.GadgetBinding

variable {ι Cl U1 Kt : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
  [DecidableEq Kt]

theorem int_hintK2 (w : Wd ι) (mul : U1 → Cl → Matrix ι ι ℤ) {u : Kt → U1} (hS : (resid2 w mul u).PosSemidef)
    (R : Cl → ι → ℤ) (t : (Kt × ι → ℤ) → ℝ≥0∞) :
    ∫⁻ n, ∫⁻ z, t z ∂(hintK2 w mul u (flat fun i => toE (R i) + n i))
        ∂(Measure.pi fun _ : Cl => N (0 : E ι) (dsq w.sh))
      = ∫⁻ z, t z ∂(RR 3 ∘ₘ N (intE (RuV mul u R)) (diagonal fun p : Kt × ι => w.sf p.2 ^ 2 - 9)) := by
  have := isMarkovKernel_RR (ι := Kt × ι) (show (0 : ℝ) < 3 by norm_num)
  have ht : Measurable t := measurable_of_countable t
  have hg : Measurable fun y : E (Kt × ι) => ∫⁻ z, t z ∂(RR 3 y) := ht.lintegral_kernel
  set C := Cmat mul u
  set S := resid2 w mul u
  have hD : (diagonal fun q : Cl × ι => w.sh q.2 ^ 2).PosSemidef := posSemidef_diag_sq fun q : Cl × ι => w.sh q.2
  let ψ : E (Kt × ι) → ℝ≥0∞ := fun m => ∫⁻ y, ∫⁻ z, t z ∂(RR 3 y) ∂(N (m + intE (RuV mul u R)) S)
  have hψ : Measurable ψ := by
    have : Measurable fun m : E (Kt × ι) => ∫⁻ y, ∫⁻ z, t z ∂(RR 3 y) ∂(linK 1 S m) := hg.lintegral_kernel
    have h2 := this.comp (measurable_add_const (intE (RuV mul u R)))
    simpa [Function.comp_def, linK_apply, mv_one] using h2
  have e1 : ∀ n : Cl → E ι, ∫⁻ z, t z ∂(hintK2 w mul u (flat fun i => toE (R i) + n i))
      = ψ (mv C (flat n)) := fun n => by
    have : (flat fun i => toE (R i) + n i) = flat n + flat fun i => toE (R i) := by
      ext q; simp [flat, add_comm]
    rw [hintK2, Kernel.lintegral_comp _ _ _ ht, linK_apply, this, map_add, mv_flat_int]
  simp only [e1]
  rw [← lintegral_map (f := fun y => ψ (mv C y)) (hψ.comp (mv C).continuous.measurable) measurable_flat,
    map_flat, ← lintegral_map hψ (mv C).continuous.measurable, map_mv hD, map_zero]
  simp only [ψ]
  rw [lintegral_N_shift (Hints.psd_conj hD C) hS _ _ hg, zero_add,
    Measure.lintegral_bind (RR 3).aemeasurable ht.aemeasurable]
  congr 2
  simp only [S, resid2, C]
  abel

theorem hint_within2 (w : Wd ι) (mul : U1 → Cl → Matrix ι ι ℤ) {u : Kt → U1} (hS : (resid2 w mul u).PosSemidef)
    (R : Cl → ι → ℤ) (t : (Kt → ι → ℤ) → ℝ≥0∞) :
    let real := ∫⁻ g, t (fun a => (∑ i, (mul (u a) i).mulVec (R i)) + g a)
      ∂(Measure.pi fun _ : Kt => D w.sf (fun _ => 0))
    let sim := ∫⁻ n, ∫⁻ z, t (fun a i => z (a, i))
        ∂(hintK2 w mul u (flat fun i => toE (R i) + n i))
        ∂(Measure.pi fun _ : Cl => N (0 : E ι) (dsq w.sh))
    let c := ENNReal.ofReal (Real.exp (r0 3 (Fintype.card Kt * Fintype.card ι)))
    real ≤ c * sim ∧ sim ≤ c * real := by
  intro real sim c
  have hs0 : ∀ i, 0 < w.sf i := w.sf_pos
  have h1 : sim = _ := int_hintK2 w mul hS R (fun z => t fun a i => z (a, i))
  have hst := step1 (ι := Kt × ι) (sg := fun p => w.sf p.2) (show (1 : ℝ) ≤ 3 by norm_num)
    (fun p => (w.sf_gt p.2).le) (intE (RuV mul u R))
  rw [Fintype.card_prod] at hst
  have e9 : (fun p : Kt × ι => w.sf p.2 ^ 2 - (3 : ℝ) ^ 2) = fun p => w.sf p.2 ^ 2 - 9 := by
    funext p; norm_num
  rw [e9] at hst
  have h2 : real = ∫⁻ z, t (fun a i => z (a, i)) ∂(Dz (fun p : Kt × ι => w.sf p.2) (intE (RuV mul u R))) := by
    have e : Dz (fun p : Kt × ι => w.sf p.2) (intE (RuV mul u R))
        = (D (fun p : Kt × ι => w.sf p.2) (fun _ => 0)).map fun z => z + RuV mul u R := by
      rw [← D_add_int, Dz_apply]; simp [intE]
    have : ∀ (a : Kt) (i : ι), IsProbabilityMeasure (D1 (w.sf i) 0) := fun _ i => isProbabilityMeasure_D1 (hs0 i) 0
    have e2 := @pi_uncurry Kt ι ℤ _ _ _ (fun (_ : Kt) (i : ι) => D1 (w.sf i) 0) this
    have e3 : D (fun p : Kt × ι => w.sf p.2) (fun _ => 0) = Measure.pi fun p : Kt × ι => D1 (w.sf p.2) 0 := rfl
    rw [e, e3, ← e2, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    refine lintegral_congr fun g => ?_
    congr 1; funext a i
    simp [RuV, add_comm]
  rw [h1, h2]
  exact ⟨(lintegral_mono' hst.1 le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul]),
    (lintegral_mono' hst.2 le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])⟩

end Rime.Lemmas.Tokens
