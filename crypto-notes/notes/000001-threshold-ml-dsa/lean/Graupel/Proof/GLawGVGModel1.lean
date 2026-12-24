import Graupel.Proof.GLawGVGModelSpec
import Graupel.Proof.Rejection.LDefs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (nI St)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ Ξ' M : Type} [Fintype Ξ] [Fintype Ξ'] [Fintype M]
variable {Y : Layout ι J}

namespace VgmodelP

lemma nI_congr (ρ : ℝ) {U : Type} (B : Ad.Acts Y U) (j : J) (b : U) (y : ι → ℝ) {x x' : ι → ℝ}
    (h : ∀ i ∈ Y.I j, x i = x' i) : nI ρ B j b y x = nI ρ B j b y x' := by
  unfold nI
  exact prod_congr rfl fun i hi => by rw [h i hi]

variable {S : Source Ξ ι} {S' : Source Ξ' ι} {Sp : Split Y S S' M} {A : Tests Y V Λ Ξ}
  {A' : Tests Y V Λ Ξ'}

noncomputable def phi (ρ : ℝ) (A : Tests Y V Λ Ξ) (hA : Avg Y S S' Sp A A') (s : St ι J (V × Λ))
    (ξ' : Ξ') (j : J) (m : M) : ℝ :=
  match s.1 j with
  | none => 1
  | some (b, true) => hA.F j b.1 b.2 ξ' m / A.P0 j b.1 b.2 / A.g j b.1 b.2 *
      nI ρ A.act j b s.2 (S'.x ξ')
  | some (b, false) => hA.Fr j b.1 b.2 ξ' m / A.P0 j b.1 b.2 / (1 - A.g j b.1 b.2)

lemma lik_split (ρ : ℝ) (hA : Avg Y S S' Sp A A') (s : St ι J (V × Λ)) (ξ' : Ξ') (μ : J → M) :
    Lb.lik S ρ A (fun j b ξ => A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2)
        (fun j b ξ => A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2) s (Sp.e.symm (ξ', μ)) =
      ∏ j, phi ρ A hA s ξ' j (μ j) := by
  unfold Lb.lik
  refine prod_congr rfl fun j _ => ?_
  have he : Sp.e (Sp.e.symm (ξ', μ)) = (ξ', μ) := Sp.e.apply_symm_apply _
  have hx : ∀ i ∈ Y.I j, S.x (Sp.e.symm (ξ', μ)) i = S'.x ξ' i := fun i hi => by
    rw [Sp.x_eq _ j i hi, he]
  unfold phi
  rcases h : s.1 j with _ | ⟨b, _ | _⟩
  · rfl
  · simp only [hA.pr_eq, he]
  · simp only [hA.pa_eq, he]
    rw [nI_congr ρ A.act j b s.2 hx]

lemma lik_avg (ρ : ℝ) (hA : Avg Y S S' Sp A A') (s : St ι J (V × Λ)) (ξ' : Ξ') :
    Lb.lik S' ρ A' (fun j b ξ => A'.pa j b.1 b.2 ξ / A'.P0 j b.1 b.2)
        (fun j b ξ => A'.pr j b.1 b.2 ξ / A'.P0 j b.1 b.2) s ξ' =
      ∏ j, ∑ m, Sp.κ j ξ' m * phi ρ A hA s ξ' j m := by
  unfold Lb.lik
  refine prod_congr rfl fun j _ => ?_
  have hact : ∀ b, nI ρ A'.act j b s.2 (S'.x ξ') = nI ρ A.act j b s.2 (S'.x ξ') := fun b => by
    unfold nI Tests.act; simp only [hA.v_eq]
  unfold phi
  rcases h : s.1 j with _ | ⟨b, _ | _⟩
  · simp [Sp.κ_sum]
  · simp only [hA.pr'_eq, hA.P0_eq, hA.g_eq, Finset.sum_div]
    refine sum_congr rfl fun m _ => ?_
    ring
  · simp only [hA.pa'_eq, hA.P0_eq, hA.g_eq, hact, Finset.sum_div, Finset.sum_mul]
    refine sum_congr rfl fun m _ => ?_
    ring

theorem Rp_eq (ρ : ℝ) (hA : Avg Y S S' Sp A A') (s : St ι J (V × Λ)) :
    Lb.Rp S ρ A s = Lb.Rp S' ρ A' s := by
  unfold Lb.Rp Lb.Dens
  rw [← Sp.e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ξ' _ => ?_
  have hw : ∀ μ : J → M, S.w (Sp.e.symm (ξ', μ)) = S'.w ξ' * ∏ j, Sp.κ j ξ' (μ j) := fun μ => by
    rw [Sp.w_eq, Sp.e.apply_symm_apply]
  simp only [hw, lik_split ρ hA, lik_avg ρ hA, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end VgmodelP

end Mldsa.LawG.VG
