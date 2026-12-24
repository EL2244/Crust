import Graupel.Proof.GLawGLInterProc
import Graupel.Proof.GLawGVGModel1
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Countable V] [Fintype Λ] {Ξ Ξ' M : Type} [Fintype Ξ] [Fintype Ξ']
  [Fintype M] {Y : Layout ι J}

namespace VgmodelP

variable {S : Source Ξ ι} {S' : Source Ξ' ι} {Sp : Split Y S S' M} {A : Tests Y V Λ Ξ}
  {A' : Tests Y V Λ Ξ'}

lemma baseR_eq (hA : Avg Y S S' Sp A A') {β : Type} (m : Move β J V) :
    Lb.Inter.baseR A m = Lb.Inter.baseR A' m := by
  rcases m with _ | ⟨B, j, a⟩
  · rfl
  · simp only [Lb.Inter.baseR, hA.P0_eq, hA.g_eq]

lemma ok_avg (hA : Avg Y S S' Sp A A') (hOk : Lb.Inter.Ok A) : Lb.Inter.Ok A' where
  g0 j b l := by rw [← hA.g_eq]; exact hOk.g0 j b l
  g1 j b l := by rw [← hA.g_eq]; exact hOk.g1 j b l
  P0 j b l := by rw [← hA.P0_eq]; exact hOk.P0 j b l
  Ps j b := by rw [← hA.P0_eq]; exact hOk.Ps j b
  pa j b l ξ' := by
    rw [hA.pa'_eq]; exact sum_nonneg fun m _ => mul_nonneg (Sp.κ_nonneg _ _ _) (hA.F_nonneg _ _ _ _ _)
  pr j b l ξ' := by
    rw [hA.pr'_eq]; exact sum_nonneg fun m _ => mul_nonneg (Sp.κ_nonneg _ _ _) (hA.Fr_nonneg _ _ _ _ _)
  tot j b ξ' := by
    have h1 : ∀ m, ∑ l, (hA.F j b l ξ' m + hA.Fr j b l ξ' m) = 1 := fun m => by
      have := hOk.tot j b (Sp.e.symm (ξ', fun _ => m))
      simpa only [hA.pa_eq, hA.pr_eq, Sp.e.apply_symm_apply] using this
    simp only [hA.pa'_eq, hA.pr'_eq, ← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one, Sp.κ_sum]

end VgmodelP

theorem specModel_ok (Y : Layout ι J) (S : Source Ξ ι) (S' : Source Ξ' ι) (Sp : Split Y S S' M) (ρ : ℝ)
    (hρ : ρ ^ 2 < 1) (A : Tests Y V Λ Ξ) (A' : Tests Y V Λ Ξ') (hA : Avg Y S S' Sp A A')
    (hOk : Lb.Inter.Ok A) {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
    (μ : Measure A₀) [IsProbabilityMeasure μ] (ch : ∀ t, Past A₀ Λ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (hL : Legal ch) (T : ℕ) :
    process S ρ A μ ch hch T = process S' ρ A' μ ch hch T := by
  have hK : Lb.Inter.K0 A ch hch = Lb.Inter.K0 A' ch hch := by
    funext t
    unfold Lb.Inter.K0
    congr 1
    funext m
    exact VgmodelP.baseR_eq hA m
  ext E hE
  rw [Lb.Inter.proc_apply S hρ hOk μ hch hL T hE,
    Lb.Inter.proc_apply S' hρ (VgmodelP.ok_avg hA hOk) μ hch hL T hE, hK]
  congr 2
  funext h
  congr 2
  funext B
  exact VgmodelP.Rp_eq ρ hA _

theorem concl_of_model (Y : Layout ι J) (S : Source Ξ ι) (S' : Source Ξ' ι) (Sp : Split Y S S' M) (ρ : ℝ)
    (hρ : ρ ^ 2 < 1) (A : Tests Y V Λ Ξ) (A' : Tests Y V Λ Ξ') (hA : Avg Y S S' Sp A A')
    (hOk : Lb.Inter.Ok A) {a : ℕ} {s0 σ eps : ℝ} (hC : Lb.Concl S' ρ A' a s0 σ eps) :
    Lb.Concl S ρ A a s0 σ eps := by
  intro β _ _ A₀ _ μ _ ch hch hL T M hM E hE
  have hsim : Avg Y S S' Sp A.simulated A'.simulated :=
    { F := fun j a l _ _ => A.P0 j a l * A.g j a l
      Fr := fun j a l _ _ => A.P0 j a l * (1 - A.g j a l)
      v_eq := rfl
      P0_eq := hA.P0_eq
      g_eq := hA.g_eq
      pa_eq := fun _ _ _ _ => rfl
      pr_eq := fun _ _ _ _ => rfl
      pa'_eq := fun j a l ξ' => by
        simp only [Tests.simulated, ← Finset.sum_mul, Sp.κ_sum, one_mul, hA.P0_eq, hA.g_eq]
      pr'_eq := fun j a l ξ' => by
        simp only [Tests.simulated, ← Finset.sum_mul, Sp.κ_sum, one_mul, hA.P0_eq, hA.g_eq]
      F_nonneg := fun j a l _ _ => mul_nonneg (hOk.P0 j a l).le (hOk.g0 j a l).le
      Fr_nonneg := fun j a l _ _ => mul_nonneg (hOk.P0 j a l).le (by linarith [hOk.g1 j a l]) }
  rw [specModel_ok Y S S' Sp ρ hρ A A' hA hOk μ ch hch hL T,
    specModel_ok Y S S' Sp ρ hρ A.simulated A'.simulated hsim hOk.sim μ ch hch hL T]
  exact hC β A₀ μ ch hch hL T M hM E hE

end Mldsa.LawG.VG
