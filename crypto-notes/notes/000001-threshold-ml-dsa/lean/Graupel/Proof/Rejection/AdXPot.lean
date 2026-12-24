import Graupel.Proof.Rejection.AdXStep
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

lemma estep_dens (hL : SpecLik ι J V) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (S : Source Ξ ι)
    (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none) :
    Estep A (Dens S ρ A al be) s j b = S.Ex (fun x => lik ρ A al be s x * (al j b x + be j b x)) ∧
      Integrable (fun z => Dens S ρ A al be (accU Y s j b z)) (gaussian ι) := by
  have h := estep_core hL hρ hg0 hg1 S al be s j b hs (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h
  exact ⟨h.2, h.1⟩

end Mldsa.LawG.Ad.XL
