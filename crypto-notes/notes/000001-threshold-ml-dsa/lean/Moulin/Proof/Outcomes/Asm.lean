import Moulin.Proof.Outcomes.Lab

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Outcomes
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false

variable {Ξ ι J V D : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Countable V] [Fintype D] [Nonempty D]

lemma supGD_add {Y : Layout ι J} {ρ Smax cap σ : ℝ} {A : ActsD Y V D} {f f' : St ι J (V × D) → ℝ}
    (hf : SupGD ρ Smax cap A σ f) (hf' : SupGD ρ Smax cap A σ f') :
    SupGD ρ Smax cap A σ fun s => f s + f' s := by
  refine ⟨fun dd => (hf.meas dd).add (hf'.meas dd), fun s j b hs => (hf.int s j b hs).add (hf'.int s j b hs),
    fun s j a hs => ?_⟩
  have e : A.EstepD ρ Smax cap (fun s => f s + f' s) s j a =
      A.EstepD ρ Smax cap f s j a + A.EstepD ρ Smax cap f' s j a := by
    unfold ActsD.EstepD
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold Estep
    rw [integral_add (hf.int s j (a, d) hs) (hf'.int s j (a, d) hs)]
    ring
  rw [e, mul_add]
  exact add_le_add (hf.le s j a hs) (hf'.le s j a hs)

end Moulin.Proof.Outcomes
