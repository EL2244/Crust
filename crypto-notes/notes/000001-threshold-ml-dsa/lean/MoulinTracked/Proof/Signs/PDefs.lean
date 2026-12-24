import Moulin.Model.Renyi.Adaptive

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Ξ : Type} [Fintype Ξ]

structure PSrc (𝔄 Ξ ι : Type) [Fintype 𝔄] [Fintype Ξ] where
  u : 𝔄 → ℝ
  u_nonneg : ∀ a, 0 ≤ u a
  sum_u : ∑ a, u a = 1
  S : 𝔄 → Src Ξ ι

variable {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

lemma meas_pair {A₀ β : Type} [MeasurableSpace A₀] (Av : β → 𝔄) :
    Measurable fun a : A₀ => (a, Av) := measurable_id.prodMk measurable_const

end MoulinTracked.Proof.Signs
