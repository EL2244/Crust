import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ Ξ' M : Type} [Fintype Ξ] [Fintype Ξ'] [Fintype M]
variable {Y : Layout ι J}

structure Split (Y : Layout ι J) (S : Source Ξ ι) (S' : Source Ξ' ι) (M : Type) [Fintype M] where
  e : Ξ ≃ Ξ' × (J → M)
  κ : J → Ξ' → M → ℝ
  κ_nonneg : ∀ j ξ' m, 0 ≤ κ j ξ' m
  κ_sum : ∀ j ξ', ∑ m, κ j ξ' m = 1
  w_eq : ∀ ξ, S.w ξ = S'.w (e ξ).1 * ∏ j, κ j (e ξ).1 ((e ξ).2 j)
  x_eq : ∀ ξ j i, i ∈ Y.I j → S.x ξ i = S'.x (e ξ).1 i

structure Avg (Y : Layout ι J) (S : Source Ξ ι) (S' : Source Ξ' ι) (Sp : Split Y S S' M)
    (A : Tests Y V Λ Ξ) (A' : Tests Y V Λ Ξ') where
  F : J → V → Λ → Ξ' → M → ℝ
  Fr : J → V → Λ → Ξ' → M → ℝ
  v_eq : A.v = A'.v
  P0_eq : A.P0 = A'.P0
  g_eq : A.g = A'.g
  pa_eq : ∀ j a l ξ, A.pa j a l ξ = F j a l (Sp.e ξ).1 ((Sp.e ξ).2 j)
  pr_eq : ∀ j a l ξ, A.pr j a l ξ = Fr j a l (Sp.e ξ).1 ((Sp.e ξ).2 j)
  pa'_eq : ∀ j a l ξ', A'.pa j a l ξ' = ∑ m, Sp.κ j ξ' m * F j a l ξ' m
  pr'_eq : ∀ j a l ξ', A'.pr j a l ξ' = ∑ m, Sp.κ j ξ' m * Fr j a l ξ' m
  F_nonneg : ∀ j a l ξ' m, 0 ≤ F j a l ξ' m
  Fr_nonneg : ∀ j a l ξ' m, 0 ≤ Fr j a l ξ' m

end Mldsa.LawG.VG
