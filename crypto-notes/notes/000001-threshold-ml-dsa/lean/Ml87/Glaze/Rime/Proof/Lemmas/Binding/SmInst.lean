import Rime.Proof.Lemmas.Binding.Defs
import Rime.Proof.Lemmas.Hints.RoundD
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Avg
-- A copy of `Rime.Proof.Lemmas.Binding.SmInst`, cut to what is used here, with no constant changed.
open Rime.Lemmas.Hints

open scoped ENNReal Classical
open Finset MeasureTheory ProbabilityTheory Matrix

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding
open Common (Fq)
open Common.Smoothing (Rq Mat)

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
