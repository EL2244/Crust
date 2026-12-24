import Graupel.Proof.Rejection.AdStepW
import Graupel.Proof.Rejection.LpShift
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma gauss_sq (v : ℝ≥0) (a s : ℝ) : ∫ x, (a - s * x) ^ 2 ∂(gaussianReal 0 v) = a ^ 2 + s ^ 2 * v := by
  have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := memLp_id_gaussianReal 1 |>.integrable le_rfl
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := h2.integrable_sq
  have hm : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have hv : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at this
    simpa [hm] using this
  have e : (fun x : ℝ => (a - s * x) ^ 2) = fun x => a ^ 2 + (-(2 * a * s) * x + s ^ 2 * x ^ 2) := by
    funext x; ring
  have j1 : Integrable (fun x : ℝ => -(2 * a * s) * x) (gaussianReal 0 v) := i1.const_mul _
  have j2 : Integrable (fun x : ℝ => s ^ 2 * x ^ 2) (gaussianReal 0 v) := i2.const_mul _
  have j12 : Integrable (fun x : ℝ => -(2 * a * s) * x + s ^ 2 * x ^ 2) (gaussianReal 0 v) := j1.add j2
  rw [e, integral_add (integrable_const _) j12, integral_add j1 j2, integral_const_mul,
    integral_const_mul, hm, hv]
  simp

lemma wl_split (θ s : ℝ) (u x z : ι → ℝ) : wl (θ • u) (x + s • z) =
    Real.exp (-(θ * (x ⬝ᵥ u)) - θ ^ 2 * normSq u / 2 + (θ * s) ^ 2 * normSq u / 2) * wl ((θ * s) • u) z := by
  unfold wl
  rw [← Real.exp_add, Clip.sq_smul, Clip.sq_smul]
  congr 1
  simp only [add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma lr_neg (w z : ι → ℝ) : lr (-w) z = wl w z := by
  unfold lr wl
  congr 1
  have : (-w) ⬝ᵥ (-w) = normSq w := by unfold normSq dotProduct; simp [pow_two]
  rw [this, neg_dotProduct, dotProduct_comm]

lemma int_wl_mul (w : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∫ z, wl w z * g z ∂(gaussian ι) = ∫ z, g (z - w) ∂(gaussian ι) := by
  have := (shiftSpec ι (-w)).2.2.2 g hg
  simp only [lr_neg, ← sub_eq_add_neg] at this
  exact this

lemma sm_wl_poly {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) (u x : ι → ℝ) :
    smooth ρ (fun y => wl (θ • u) y * (-(y ⬝ᵥ u) - θ * (1 - ρ ^ 2) * normSq u) ^ 2) x =
          smooth ρ (wl (θ • u)) x * ((x ⬝ᵥ u) ^ 2 + (1 - ρ ^ 2) * normSq u) := by
  set s := √(1 - ρ ^ 2) with hs
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  set K := Real.exp (-(θ * (x ⬝ᵥ u)) - θ ^ 2 * normSq u / 2 + (θ * s) ^ 2 * normSq u / 2)
  have hm : Measurable fun z : ι → ℝ => (-((x + s • z) ⬝ᵥ u) - θ * (1 - ρ ^ 2) * normSq u) ^ 2 := by
    have : Measurable fun z : ι → ℝ => (x + s • z) ⬝ᵥ u :=
      (Clip.cw_meas_dot u).comp (measurable_const.add (measurable_id.const_smul s))
    exact ((this.neg.sub measurable_const).pow_const 2)
  have e1 : smooth ρ (fun y => wl (θ • u) y * (-(y ⬝ᵥ u) - θ * (1 - ρ ^ 2) * normSq u) ^ 2) x =
      K * ∫ z, wl ((θ * s) • u) z * (-((x + s • z) ⬝ᵥ u) - θ * (1 - ρ ^ 2) * normSq u) ^ 2 ∂(gaussian ι) := by
    unfold smooth
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [wl_split]; ring
  have e2 : smooth ρ (wl (θ • u)) x = K * ∫ z, wl ((θ * s) • u) z ∂(gaussian ι) := by
    unfold smooth
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [wl_split]
    rfl
  rw [e1, e2, StepP.int_wl, mul_one, int_wl_mul _ hm]
  have e3 : ∀ z : ι → ℝ, (-((x + s • (z - (θ * s) • u)) ⬝ᵥ u) - θ * (1 - ρ ^ 2) * normSq u) ^ 2 =
      (-(x ⬝ᵥ u) - s * (z ⬝ᵥ u)) ^ 2 := fun z => by
    have : normSq u = u ⬝ᵥ u := by unfold normSq dotProduct; simp [pow_two]
    simp only [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    rw [← hs2, this]; ring
  simp_rw [e3]
  rw [Clip.integral_dot u (f := fun t => (-(x ⬝ᵥ u) - s * t) ^ 2) (by fun_prop), gauss_sq]
  rw [Real.coe_toNNReal _ (by unfold normSq; positivity), hs2]
  ring

end Mldsa.LawG.Lb.LStepP
