import Graupel.Statement.Delivery.Attempt
import Graupel.Statement.OneMore.Game
open Graupel.Reshare.Range
/-! # Graupel: the share of good challenges

Each attempt draws 16 challenges by SampleInBall from fresh hash values and takes the first good one. The share of good
challenges is the chance that one such draw is good. Sampling gives about 0.69. -/
noncomputable section
namespace Graupel.Luck
open Classical Common
open Graupel.Reshare.Range (chance chance_each chance_le_one)

/-- The chance that SampleInBall of a uniform hash value is a good challenge. -/
def goodShare : ℝ := ((unif Out).toOuterMeasure {o | GoodChallenge (sampleInBall o)}).toReal
theorem goodShare_eq : goodShare = filterRate := rfl

theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := chance_le_one p (· ∈ s)
theorem outer_compl {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure sᶜ = 1 - p.toOuterMeasure s := by
  have sum : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
    exact tsum_congr fun x => Set.indicator_self_add_compl_apply s p x
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one p s)) (by rw [add_comm]; exact sum)
theorem goodShare_le_one : goodShare ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
  rw [ENNReal.ofReal_one]; exact outer_le_one _ _)
theorem goodShare_nonneg : 0 ≤ goodShare := ENNReal.toReal_nonneg

/-- No challenge among the 16 is good with chance (1 - g) ^ 16. -/
theorem challengeDraw_none : (challengeDraw none).toReal = (1 - goodShare) ^ 16 := by
  have e : challengeDraw none = Reshare.Range.chance (each 16 fun _ => (unif Out).map sampleInBall) (fun v => ∀ l, ¬ GoodChallenge (v l)) := by
    rw [challengeDraw, PMF.map_apply, Reshare.Range.chance, PMF.toOuterMeasure_apply]
    refine tsum_congr fun c => ?_
    simp only [Set.indicator, Set.mem_setOf_eq, eq_comm (a := (none : Option (Fin 16 × Challenge))), Option.map_eq_none_iff]
    congr 1
    simp only [firstGood, firstGood, List.find?_eq_none, decide_eq_true_eq]
    exact propext ⟨fun h l => h l (List.mem_finRange l), fun h l _ => h l⟩
  have h16 := chance_each 16 (fun _ => (unif Out).map sampleInBall) (fun (_ : Fin 16) c => ¬ GoodChallenge c)
  have one : Reshare.Range.chance ((unif Out).map sampleInBall) (fun c => ¬ GoodChallenge c) = 1 - ENNReal.ofReal goodShare := by
    rw [goodShare, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)), Reshare.Range.chance,
      PMF.toOuterMeasure_map_apply, ← outer_compl]
    rfl
  rw [e.trans h16, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 goodShare_le_one) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal goodShare_nonneg]
end Graupel.Luck
