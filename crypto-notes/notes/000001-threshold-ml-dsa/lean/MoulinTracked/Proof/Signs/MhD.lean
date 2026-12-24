import MoulinTracked.Proof.Signs.MhC
import Moulin.Proof.Renyi.AdPrimA
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]

theorem rem_sq (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (Ks : Finset ℕ) :
    ∫ u, (S.F ρ u - ∑ K ∈ Ks, wick (projK S ρ K) u) ^ 2 ∂(γ ι) =
      ∫ u, S.F ρ u ^ 2 ∂(γ ι) - ∑ K ∈ Ks, ∫ u, wick (projK S ρ K) u ^ 2 ∂(γ ι) := by
  classical
  set F := S.F ρ with hFdef
  set Pk : ℕ → (ι → ℝ) → ℝ := fun K => wick (projK S ρ K) with hPk
  have tF : Tame F := tame_srcF S hρ.le hρ1
  have tP : ∀ K, Tame (Pk K) := fun K => tame_wick _
  have tS : Tame fun u => ∑ K ∈ Ks, Pk K u := Tame.sum Ks fun K _ => tP K
  have tR : Tame fun u => F u - ∑ K ∈ Ks, Pk K u := tF.sub tS
  have ha : ∀ K ∈ Ks, ∫ u, (F u - ∑ K' ∈ Ks, Pk K' u) * Pk K u ∂(γ ι) = 0 := by
    intro K hK
    have e : ∀ u, (F u - ∑ K' ∈ Ks, Pk K' u) * Pk K u =
        (F u - Pk K u) * Pk K u - ∑ K' ∈ Ks.erase K, Pk K' u * Pk K u := fun u => by
      rw [← Finset.add_sum_erase Ks _ hK, ← Finset.sum_mul]
      ring
    simp only [e]
    rw [integral_sub ((tF.sub (tP K)).mul (tP K)).integrable
      (Tame.sum _ fun K' _ => (tP K').mul (tP K)).integrable,
      integral_finsetSum _ fun K' _ => ((tP K').mul (tP K)).integrable]
    rw [show ∫ u, (F u - Pk K u) * Pk K u ∂(γ ι) = 0 from
      projK_chaos S hρ hρ1 K (projK S ρ K) (projK_hom S ρ K)]
    rw [sum_eq_zero fun K' hK' => projK_orth S ρ (Finset.ne_of_mem_erase hK') (projK S ρ K)
      (projK_hom S ρ K)]
    simp
  have hb : ∫ u, (F u - ∑ K ∈ Ks, Pk K u) ^ 2 ∂(γ ι) =
      ∫ u, (F u - ∑ K ∈ Ks, Pk K u) * F u ∂(γ ι) := by
    have e : ∀ u, (F u - ∑ K ∈ Ks, Pk K u) ^ 2 = (F u - ∑ K ∈ Ks, Pk K u) * F u -
        ∑ K ∈ Ks, (F u - ∑ K' ∈ Ks, Pk K' u) * Pk K u := fun u => by
      rw [← Finset.mul_sum]; ring
    simp only [e]
    rw [integral_sub (tR.mul tF).integrable (Tame.sum _ fun K _ => tR.mul (tP K)).integrable,
      integral_finsetSum _ fun K _ => (tR.mul (tP K)).integrable, sum_eq_zero ha, sub_zero]
  have hc : ∀ K, ∫ u, Pk K u * F u ∂(γ ι) = ∫ u, Pk K u ^ 2 ∂(γ ι) := fun K => by
    have e : ∀ u, Pk K u * F u = Pk K u ^ 2 + (F u - Pk K u) * Pk K u := fun u => by ring
    simp only [e]
    rw [integral_add ((tP K).pow 2).integrable ((tF.sub (tP K)).mul (tP K)).integrable,
      show ∫ u, (F u - Pk K u) * Pk K u ∂(γ ι) = 0 from
        projK_chaos S hρ hρ1 K (projK S ρ K) (projK_hom S ρ K), add_zero]
  rw [hb]
  have e : ∀ u, (F u - ∑ K ∈ Ks, Pk K u) * F u = F u ^ 2 - ∑ K ∈ Ks, Pk K u * F u := fun u => by
    rw [← Finset.sum_mul]; ring
  simp only [e]
  rw [integral_sub (tF.pow 2).integrable (Tame.sum _ fun K _ => (tP K).mul tF).integrable,
    integral_finsetSum _ fun K _ => ((tP K).mul tF).integrable]
  simp only [hc]
  rfl

end MoulinTracked.Proof.Signs
