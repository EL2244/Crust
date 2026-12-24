import Graupel.Proof.TwoRoundTable
import Graupel.Witness.Lemmas
namespace Graupel.Proof.Two.Flood
export Graupel (SumRequest lockPlaces)
end Graupel.Proof.Two.Flood
namespace Graupel.Proof.Two.Round
export Graupel (tableSampler)
end Graupel.Proof.Two.Round
noncomputable section
namespace Graupel.Proof.Two.Round
open Classical Finset Graupel.Proof.Games Common Real Graupel.Proof.Two.Flood
open Graupel.Proof.Games.Engine (Near)
open Common.Gauss (rho theta rho_pos theta_pos gauss_apply)
open Common.Hop (moment)
open scoped ENNReal

theorem _root_.Graupel.Witness.smudgingRuns : Witness.SmudgingRuns := fun k T hT => by
  have m : 0 ≤ (SmudgeStep.cap T k) := by cases k <;> simp only [SmudgeStep.cap] <;> positivity
  have z : 0 < k.size T := by
    cases k <;> simp only [SmudgeStep.size, lockPlaces] <;> first | omega | (split_ifs <;> omega)
  have z' : (0 : ℝ) < k.size T := by exact_mod_cast z
  let x : SumRequest tableSampler := ⟨k, k.size T, k.parties T, fun _ _ => ⟨(0, 2), by norm_num⟩, fun _ => -√((SmudgeStep.cap T k) / k.size T)⟩
  have e : ∑ i, x.shift i ^ 2 = (SmudgeStep.cap T k) := by
    simp only [x, SumRequest.shift, tableSampler, sum_const_zero, zero_sub, neg_neg, sq_sqrt (div_nonneg m z'.le), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact ⟨x, rfl, rfl, rfl, fun _ _ => rfl, e, le_rfl, by cases k <;> simp [x, SmudgeStep.parties, hT], le_rfl, e.le⟩
end Graupel.Proof.Two.Round
