import Moulin.Model.Renyi.Adaptive

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

lemma pot_mono_c {A : Acts Y V} {f : St ι J V → ℝ} {c c' : ℝ} (h : Pot A f c) (hc : c ≤ c') :
    Pot A f c' := by
  obtain ⟨Λ, h1, h2, h3, h4⟩ := h
  exact ⟨Λ, h1, h2, h3, h4.trans hc⟩

end MoulinTracked.Proof.Signs
