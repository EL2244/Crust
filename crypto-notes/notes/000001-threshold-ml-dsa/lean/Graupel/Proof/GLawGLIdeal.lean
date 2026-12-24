import Graupel.Proof.GLawGLLin
import Graupel.Proof.Rejection.AdIdeal
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init Tame Unt RejC AccC uD aI isRej)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {U : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

namespace LIdealP

open Mldsa.LawG.Ad.IdealP Mldsa.LawG.Ad.LikP

noncomputable def Ψw (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U) (j : J) : (ι → ℝ) → ℝ :=
  fun w => match d j with
    | some (b, false) => W j b w
    | _ => 1

variable {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ}

lemma tame_Ψw (hF : Fam ρ B W) (d : Dst J U) (j : J) : Tame (Ψw W d j) := by
  unfold Ψw
  rcases d j with _ | ⟨b, _ | _⟩
  · exact tame_one
  · exact hF.tame j b
  · exact tame_one

lemma dep_Ψw (hF : Fam ρ B W) (d : Dst J U) (j : J) : Reads (Y.I j) (Ψw W d j) := by
  unfold Ψw
  rcases d j with _ | ⟨b, _ | _⟩
  · exact fun _ _ _ => rfl
  · exact hF.dep j b
  · exact fun _ _ _ => rfl

lemma Ψw_none {d : Dst J U} {j : J} (h : d j = none) : Ψw W d j = fun _ => 1 := by
  funext w; unfold Ψw; rw [h]

lemma Ψw_rej {d : Dst J U} {j : J} {b : U} (h : d j = some (b, false)) : Ψw W d j = W j b := by
  funext w; unfold Ψw; rw [h]

lemma sm_const_mul (c : ℝ) (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    smooth ρ (fun y => c * Φ y) x = c * smooth ρ Φ x := by
  unfold smooth; exact integral_const_mul _ _

lemma lik_ideal (hF : Fam ρ B W) (s : St ι J U) (x : ι → ℝ) :
    Ad.lik ρ B (aI ρ B) (bW ρ B W) s x = ∏ j, cf ρ B (Ψw W s.1) s.2 x j (s.1 j) := by
  have hρ : ρ ^ 2 < 1 := by nlinarith [hF.ρ_pos, hF.ρ_lt]
  rw [lik_eq]
  refine prod_congr rfl fun j _ => ?_
  rcases h : s.1 j with _ | ⟨b, _ | _⟩
  · simp only [fac, cf, Ψw_none h, sm_one]
  · have hg := (sub_pos.2 (hF.g_lt j b)).ne'
    simp only [fac, cf, Ψw_rej h, bW, sm_const_mul]
    field_simp
  · simp only [fac, cf, accF, aI, nI_eq hρ]
    have := (hF.g_pos j b).ne'
    field_simp

lemma WD_eq' (d : Dst J U) (w : ι → ℝ) : ∏ j, pf (Ψw W d) w j (d j) = WD W d w := by
  rw [LinP.WD_eq]
  refine prod_congr rfl fun j _ => ?_
  rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp [pf, Ψw, h, LinP.wf]

lemma dens_ideal (S : Source Ξ ι) (hF : Fam ρ B W) (s : St ι J U) :
    Integrable (fun z => (fun w => WD W s.1 w * S.F ρ (w - uD ρ B s.1))
      (merge (AccC Y s.1)ᶜ s.2 z)) (gaussian ι) ∧
    Ad.Dens S ρ B (aI ρ B) (bW ρ B W) s =
      LawG.mg (AccC Y s.1)ᶜ (fun w => WD W s.1 w * S.F ρ (w - uD ρ B s.1)) s.2 := by
  have H := core S hF.ρ_pos hF.ρ_lt B s.1 (Ψw W s.1) (tame_Ψw hF s.1) (dep_Ψw hF s.1) s.2
  simp only [WD_eq'] at H
  refine ⟨H.1, ?_⟩
  rw [Ad.Dens, ← H.2]
  exact Ex_congr S fun x => lik_ideal hF s x

end LIdealP

open Mldsa.LawG.Lb.LIdealP Mldsa.LawG.Ad.IdealP Mldsa.LawG.Ad.LikP in
theorem specIdeal (Ξ ι J U : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] : SpecIdeal Ξ ι J U := by
  intro Y S ρ B W hF
  have hρ : ρ ^ 2 < 1 := by nlinarith [hF.ρ_pos, hF.ρ_lt]
  have mFu : ∀ u : ι → ℝ, Measurable fun w : ι → ℝ => S.F ρ (w - u) := fun u =>
    (measurable_F S hρ).comp (measurable_id.sub_const _)
  have mWD : ∀ d, Measurable (WD W d) := fun d => (LinP.tame_WD hF.tame d).1
  refine ⟨fun s => ?_, fun s j Φ hj hΦ hdΦ => ?_⟩
  · obtain ⟨hi, he⟩ := Lb.LIdealP.dens_ideal S hF s
    rw [he, PP, TP, ← Unt_union]
    rw [← Unt_union] at hi
    exact mg_union _ _ ((mWD s.1).mul (mFu _)) s.2 hi
  · have hfree : isRej (s.1 j) = false := by rw [hj]; rfl
    let Ψ : J → (ι → ℝ) → ℝ := fun j' => if j' = j then Φ else Ψw W s.1 j'
    have Ψj : Ψ j = Φ := if_pos rfl
    have Ψne : ∀ j', j' ≠ j → Ψ j' = Ψw W s.1 j' := fun j' h => if_neg h
    have tΨ : ∀ j', Tame (Ψ j') := fun j' => by
      by_cases h : j' = j
      · rw [h, Ψj]; exact hΦ
      · rw [Ψne j' h]; exact tame_Ψw hF s.1 j'
    have dΨ : ∀ j', Reads (Y.I j') (Ψ j') := fun j' => by
      by_cases h : j' = j
      · subst h; rw [Ψj]; exact hdΦ
      · rw [Ψne j' h]; exact dep_Ψw hF s.1 j'
    have H := core S hF.ρ_pos hF.ρ_lt B s.1 Ψ tΨ dΨ s.2
    have cfne : ∀ x j', j' ≠ j → ∀ o : Option (U × Bool), cf ρ B Ψ s.2 x j' o = cf ρ B (Ψw W s.1) s.2 x j' o :=
      fun x j' h o => by
        rcases o with _ | ⟨b, _ | _⟩ <;> simp only [cf, Ψne j' h]
    have pfne : ∀ w j', j' ≠ j → ∀ o : Option (U × Bool), pf Ψ w j' o = pf (Ψw W s.1) w j' o :=
      fun w j' h o => by
        rcases o with _ | ⟨b, _ | _⟩ <;> simp only [pf, Ψne j' h]
    have lhs : ∀ x, Ad.lik ρ B (aI ρ B) (bW ρ B W) s x * smooth ρ Φ x =
        ∏ j', cf ρ B Ψ s.2 x j' (s.1 j') := fun x => by
      rw [Lb.LIdealP.lik_ideal hF s x, Fintype.prod_eq_mul_prod_compl j,
        Fintype.prod_eq_mul_prod_compl j (fun j' => cf ρ B Ψ s.2 x j' (s.1 j')),
        prod_congr rfl fun j' hj' => (cfne x j' (by simpa using hj') (s.1 j')).symm, hj]
      simp only [cf, Ψw_none hj, sm_one, Ψj]
      ring
    have hprod : ∀ w, ∏ j', pf Ψ w j' (s.1 j') = Φ w * WD W s.1 w := fun w => by
      rw [← WD_eq', Fintype.prod_eq_mul_prod_compl j,
        Fintype.prod_eq_mul_prod_compl j (fun j' => pf (Ψw W s.1) w j' (s.1 j')),
        prod_congr rfl fun j' hj' => pfne w j' (by simpa using hj') (s.1 j'), hj]
      simp only [pf, Ψj, Ψw_none hj]
      ring
    have hf : (fun w => (∏ j', pf Ψ w j' (s.1 j')) * S.F ρ (w - uD ρ B s.1)) =
        fun w => Φ w * (WD W s.1 w * S.F ρ (w - uD ρ B s.1)) :=
      funext fun w => by rw [hprod w, mul_assoc]
    rw [hf] at H
    have hpull : ∀ z, Φ z * TP ρ B W s.1 (S.F ρ) z =
        LawG.mg (RejC Y s.1) (fun w => Φ w * (WD W s.1 w * S.F ρ (w - uD ρ B s.1))) z :=
      fun z => by
        unfold TP LawG.mg
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only
        rw [hdΦ (merge (RejC Y s.1) z w) z fun i hi => merge_not_mem (not_RejC hfree hi) z w]
    have mf : Measurable fun w => Φ w * (WD W s.1 w * S.F ρ (w - uD ρ B s.1)) :=
      hΦ.1.mul ((mWD s.1).mul (mFu _))
    rw [Ex_congr S lhs, H.2, ← Unt_union]
    have hi := H.1
    rw [← Unt_union] at hi
    rw [mg_union _ _ mf s.2 hi]
    exact congrArg (fun f => LawG.mg (Unt Y s.1) f s.2) (funext fun z => (hpull z).symm)

end Mldsa.LawG.Lb
