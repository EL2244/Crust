import Rime.Proof.Lemmas.Binding.Defs
import Rime.Proof.Lemmas.Hints.RoundD
import Rime.Proof.Lemmas.Smoothing.Avg
open Rime.Lemmas.Hints

open scoped ENNReal Classical
open Finset MeasureTheory ProbabilityTheory Matrix

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding
open Common (Fq)
open Common.Smoothing (Rq Mat)

section agree
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Dpmf (s μ : ι → ℝ) (hs : ∀ i, 0 < s i) : PMF (ι → ℤ) :=
  haveI := isProbabilityMeasure_D hs μ
  (D s μ).toPMF

theorem Dpmf_apply (s μ : ι → ℝ) (hs : ∀ i, 0 < s i) (z : ι → ℤ) :
    Dpmf s μ hs z = ENNReal.ofReal (∏ i, dpm (s i) (μ i) (z i)) := by
  rw [Dpmf, Measure.toPMF_apply, D_singleton]

end agree

section mldsa
open Common.Smoothing (barA red blocks)

theorem Ex_unif_ind {α : Type*} [Fintype α] [Nonempty α] (B : α → Prop) {r : ℝ}
    (h : (#{A | B A} : ℝ) / (Fintype.card α : ℝ) ≤ r) :
    Ex (PMF.uniformOfFintype α) (fun A => ind (B A)) ≤ ENNReal.ofReal r := by
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have e : Ex (PMF.uniformOfFintype α) (fun A => ind (B A))
      = ENNReal.ofReal ((#{A | B A} : ℝ) / (Fintype.card α : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Ex, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ind, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [e]; exact ENNReal.ofReal_le_ofReal h

end mldsa

end Rime.Lemmas.Binding
