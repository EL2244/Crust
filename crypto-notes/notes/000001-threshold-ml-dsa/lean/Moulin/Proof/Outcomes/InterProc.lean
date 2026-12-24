import Moulin.Proof.Outcomes.InterBase

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Outcomes.InterD

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β]

noncomputable def kdL (ρ : ℝ) (L' : Acts Y (V × D)) (al be : J → V × D → (ι → ℝ) → ℝ)
    (x : β → ι → ℝ) (m : Move β J V) (o : ObsL D ι) : ℝ :=
  match (m : Option (β × J × V)), o.1 with
  | some m, some d => if o.2.1 then
      al m.2.1 (m.2.2, d) (x m.1) / L'.g m.2.1 (m.2.2, d) * nI ρ L' m.2.1 (m.2.2, d) o.2.2 (x m.1)
    else be m.2.1 (m.2.2, d) (x m.1) / (1 - L'.g m.2.1 (m.2.2, d))
  | _, _ => 1

section KdL

variable {ρ : ℝ} {L' : Acts Y (V × D)} {al be : J → V × D → (ι → ℝ) → ℝ} {x : β → ι → ℝ}

lemma kdL_acc (B : β) (j : J) (a : V) (d : D) (z : ι → ℝ) :
    kdL ρ L' al be x (some (B, j, a) : Move β J V) (some d, true, z) =
      al j (a, d) (x B) / L'.g j (a, d) * nI ρ L' j (a, d) z (x B) := rfl

lemma kdL_rej (B : β) (j : J) (a : V) (d : D) (z : ι → ℝ) :
    kdL ρ L' al be x (some (B, j, a) : Move β J V) (some d, false, z) =
      be j (a, d) (x B) / (1 - L'.g j (a, d)) := rfl

lemma kdL_idle (o : ObsL D ι) : kdL ρ L' al be x (none : Option (β × J × V)) o = 1 := by
  rcases o with ⟨_ | d, o⟩ <;> rfl

end KdL

lemma respondD_some {ρ : ℝ} (A' : ActsD Y V D) (x : β → ι → ℝ) (B : β) (j : J) (a : V) :
    respondD ρ A' x (some (B, j, a) : Move β J V) = stepD ρ A' j a (x B) := rfl

lemma gauss_mask {ρ : ℝ} (hρ : ρ ^ 2 < 1) {W : Type} [Countable W] (L : Acts Y W) (j : J) (b : W) (x : ι → ℝ)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (mask (Y.I j) z) * ENNReal.ofReal (nI ρ L j b (mask (Y.I j) z) x) ∂(γ ι) =
      ∫⁻ z, F (mask (Y.I j) (x + L.v j b + √(1 - ρ ^ 2) • z)) ∂(γ ι) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have hmA : Measurable fun z : ι → ℝ => mask (Y.I j) (x + L.v j b + √(1 - ρ ^ 2) • z) :=
    (measurable_mask' _).comp (by fun_prop)
  have e1 := lintegral_map (μ := γ ι) hF hmA
  rw [map_mask hφ, lintegral_map hF (measurable_mask' _)] at e1
  have hk : Measurable fun y : ι → ℝ =>
      ENNReal.ofReal (∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((x + L.v j b) i) (y i)) :=
    (measurable_prod_k1 _ _ _).ennreal_ofReal
  have e2 := lintegral_withDensity_eq_lintegral_mul (γ ι) hk
    (show Measurable fun y => F (mask (Y.I j) y) from hF.comp (measurable_mask' (Y.I j)))
  rw [← e1, e2]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm, nI_mask, nI_eq_k1 hρ]

structure Wts (A A' : ActsD Y V D) (L' : Acts Y (V × D)) (al be : J → V × D → (ι → ℝ) → ℝ) :
    Prop where
  v : ∀ j b, L'.v j b = A'.v j b.1
  g : ∀ j b, L'.g j b = ∑ d, A.g j b.1 d
  al0 : ∀ j b x, 0 ≤ al j b x
  be0 : ∀ j b x, 0 ≤ be j b x
  al_w : ∀ j a d x, A.w j a d * al j (a, d) x = A'.p j a d x
  be_w : ∀ j a x, ∑ d, A.w j a d * be j (a, d) x = 1 - ∑ d, A'.p j a d x

lemma baseL_some2 (A : ActsD Y V D) (ρ Smax cap : ℝ) (B : β) (j : J) (a : V) :
    baseL A ρ Smax cap (some (B, j, a) : Move β J V) = ∑ d, ENNReal.ofReal (A.w j a d) •
      (ENNReal.ofReal (∑ d', A.g j a d') • (γ ι).map (fun z => ((true, mask (Y.I j) z) : Obs ι)) +
        ENNReal.ofReal (1 - ∑ d', A.g j a d') • Measure.dirac (false, 0)).map
        (fun o => ((some d, o) : ObsL D ι)) := rfl

section Step

variable {ρ Smax cap : ℝ} {A A' : ActsD Y V D} {L' : Acts Y (V × D)}
  {al be : J → V × D → (ι → ℝ) → ℝ}

lemma measurable_kdL (hρ : ρ ^ 2 < 1) (x : β → ι → ℝ) (m : Move β J V) :
    Measurable fun o : ObsL D ι => kdL ρ L' al be x m o := by
  refine measurable_from_prod_countable_right fun od => ?_
  refine measurable_from_prod_countable_right fun b => ?_
  rcases hm : (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · rcases od with _ | d <;> exact measurable_const
  · rcases od with _ | d
    · exact measurable_const
    · cases b
      · exact measurable_const
      · show Measurable fun z : ι → ℝ => al j (a, d) (x B) / L'.g j (a, d) * nI ρ L' j (a, d) z (x B)
        exact measurable_const.mul (measurable_nI hρ L' j (a, d) (x B))

theorem dens_step (hρ : ρ ^ 2 < 1) (h0 : ∀ j a d, 0 ≤ A.g j a d) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (hW : Wts A A' L' al be) (x : β → ι → ℝ) (m : Move β J V)
    {f : ObsD D ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ o, f o ∂(respondD ρ A' x m) =
      ∫⁻ o, f (proj o) * ENNReal.ofReal (kdL ρ L' al be x m o) ∂(baseL A ρ Smax cap m) := by
  rcases hm : (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · simp only [baseL, respondD]
    rw [lintegral_dirac, lintegral_dirac, kdL_idle]
    simp [proj]
  · have hG0 := hpos j a
    have hG1 := hlt j a
    set G := ∑ d, A.g j a d with hG
    have hLg : ∀ d, L'.g j (a, d) = G := fun d => hW.g j (a, d)
    have hφ : 0 < 1 - ρ ^ 2 := by linarith
    have hmd : ∀ d, Measurable fun z : ι → ℝ =>
        ((some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) : ObsD D ι) := fun d =>
      measurable_const.prodMk ((measurable_mask' _).comp (by fun_prop))
    have hL : ∫⁻ o, f o ∂(respondD ρ A' x (some (B, j, a) : Move β J V)) =
        (∑ d, ENNReal.ofReal (A'.p j a d (x B)) *
          ∫⁻ z, f (some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) ∂(γ ι)) +
        ENNReal.ofReal (1 - ∑ d, A'.p j a d (x B)) * f (none, 0) := by
      rw [respondD_some, stepD, lintegral_add_measure, lintegral_finsetSum_measure,
        lintegral_smul_measure, lintegral_dirac]
      congr 1
      refine sum_congr rfl fun d _ => ?_
      rw [lintegral_smul_measure, lintegral_map hf (hmd d)]
      rfl
    have hmo : ∀ d, Measurable fun o : Obs ι =>
        f (proj ((some d, o) : ObsL D ι)) * ENNReal.ofReal (kdL ρ L' al be x (some (B, j, a) : Move β J V)
          ((some d, o) : ObsL D ι)) := fun d =>
      ((hf.comp measurable_proj).mul (measurable_kdL hρ x _).ennreal_ofReal).comp measurable_prodMk_left
    have hmf : Measurable fun o : ObsL D ι =>
        f (proj o) * ENNReal.ofReal (kdL ρ L' al be x (some (B, j, a) : Move β J V) o) :=
      (hf.comp measurable_proj).mul (measurable_kdL hρ x _).ennreal_ofReal
    have hR : ∀ d, ∫⁻ o, f (proj o) * ENNReal.ofReal (kdL ρ L' al be x (some (B, j, a) : Move β J V) o)
        ∂((ENNReal.ofReal G • (γ ι).map (fun z => ((true, mask (Y.I j) z) : Obs ι)) +
          ENNReal.ofReal (1 - G) • Measure.dirac (false, 0)).map (fun o => ((some d, o) : ObsL D ι))) =
        ENNReal.ofReal (G * (al j (a, d) (x B) / G)) *
          ∫⁻ z, f (some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) ∂(γ ι) +
        ENNReal.ofReal ((1 - G) * (be j (a, d) (x B) / (1 - G))) * f (none, 0) := fun d => by
      rw [lintegral_map hmf (by fun_prop : Measurable fun o : Obs ι => ((some d, o) : ObsL D ι)),
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_map (hmo d) (measurable_const.prodMk (measurable_mask' _)), lintegral_dirac]
      have hacc : ∀ z : ι → ℝ, f (proj ((some d, (true, mask (Y.I j) z)) : ObsL D ι)) *
          ENNReal.ofReal (kdL ρ L' al be x (some (B, j, a) : Move β J V) (some d, true, mask (Y.I j) z)) =
          ENNReal.ofReal (al j (a, d) (x B) / G) *
            (f (some d, mask (Y.I j) z) * ENNReal.ofReal (nI ρ L' j (a, d) (mask (Y.I j) z) (x B))) := by
        intro z
        rw [kdL_acc, hLg, ENNReal.ofReal_mul (div_nonneg (hW.al0 _ _ _) hG0.le)]
        change f (some d, mask (Y.I j) z) * _ = _
        ring
      simp only [hacc]
      rw [lintegral_const_mul _ (show Measurable fun z : ι → ℝ => f (some d, mask (Y.I j) z) *
          ENNReal.ofReal (nI ρ L' j (a, d) (mask (Y.I j) z) (x B)) from
        (hf.comp (measurable_const.prodMk (measurable_mask' _))).mul
          ((measurable_nI hρ L' j (a, d) (x B)).comp (measurable_mask' _)).ennreal_ofReal)]
      rw [show (∫⁻ z, f (some d, mask (Y.I j) z) * ENNReal.ofReal (nI ρ L' j (a, d) (mask (Y.I j) z) (x B))
          ∂(γ ι)) = ∫⁻ z, f (some d, mask (Y.I j) (x B + L'.v j (a, d) + √(1 - ρ ^ 2) • z)) ∂(γ ι) from
        gauss_mask hρ L' j (a, d) (x B) (F := fun y => f (some d, y)) (hf.comp measurable_prodMk_left)]
      rw [hW.v j (a, d), kdL_rej, hLg]
      have hp0 : f (proj ((some d, false, 0) : ObsL D ι)) = f (none, 0) := rfl
      rw [hp0, ENNReal.ofReal_mul hG0.le, ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 - G)]
      simp only [smul_eq_mul]
      ring
    rw [hL, baseL_some2, lintegral_finsetSum_measure, ← hG]
    simp only [lintegral_smul_measure, smul_eq_mul, hR, mul_add, sum_add_distrib]
    have ea : ∀ d, ENNReal.ofReal (A.w j a d) * (ENNReal.ofReal (G * (al j (a, d) (x B) / G)) *
        ∫⁻ z, f (some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) ∂(γ ι)) =
        ENNReal.ofReal (A'.p j a d (x B)) *
          ∫⁻ z, f (some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) ∂(γ ι) := fun d => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (w_nonneg h0 j a d), mul_div_cancel₀ _ hG0.ne',
        hW.al_w]
    have eb : ∑ d, ENNReal.ofReal (A.w j a d) *
        (ENNReal.ofReal ((1 - G) * (be j (a, d) (x B) / (1 - G))) * f (none, 0)) =
        ENNReal.ofReal (1 - ∑ d, A'.p j a d (x B)) * f (none, 0) := by
      have hG1' : (1 - G) ≠ 0 := by linarith
      have e3 : ∀ d, ENNReal.ofReal (A.w j a d) *
          (ENNReal.ofReal ((1 - G) * (be j (a, d) (x B) / (1 - G))) * f (none, 0)) =
          ENNReal.ofReal (A.w j a d * be j (a, d) (x B)) * f (none, 0) := fun d => by
        rw [mul_div_cancel₀ _ hG1', ← mul_assoc, ← ENNReal.ofReal_mul (w_nonneg h0 j a d)]
      rw [sum_congr rfl fun d _ => e3 d, ← sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (w_nonneg h0 j a d) (hW.be0 _ _ _), hW.be_w]
    simp only [ea, eb]

end Step

end Moulin.Proof.Outcomes.InterD
