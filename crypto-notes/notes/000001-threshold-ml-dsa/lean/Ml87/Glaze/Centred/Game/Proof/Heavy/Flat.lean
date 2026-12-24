import Ml87.Glaze.Centred.Game.Proof.Heavy.Reals
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Flat` at the constants of ML-DSA-87.
/-! # The kept words -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

namespace Pairs
/-- What the rule on first words asks of the pairs that vector `t` does not read. -/
def spare (t : Fin 257) (j : Fin 129) : Set (ℝ × ℝ) := if 2 * j.val < Twist.len t then Set.univ else Twist.big
/-- The chance that these pairs are kept. -/
def share (t : Fin 257) : ℝ≥0∞ := ∏ j, Twist.unit (spare t j)

theorem measurableSet_kept (t : Fin 257) : MeasurableSet (Twist.keptSet t) :=
  Twist.measurable_words (MeasurableSet.of_discrete (s := {w | Pingo.Scores.Kept t w}))

theorem restrict_spare (t : Fin 257) : even.restrict (Set.univ.pi (spare t)) = share t • Twist.base t := by
  rw [even, Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Twist.base_eq, Measure.pi_pi, share, smul_eq_mul, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  unfold spare Twist.part
  split_ifs
  · rw [measure_univ, one_mul, Measure.restrict_univ]
  · rw [mul_comm, cond_mul_eq_inter Twist.measurableSet_big, Measure.restrict_apply (hs j), Set.inter_comm]

theorem long_kept (t : Fin 257) {s : Set Twist.Reals} (m : MeasurableSet s) (h : s ⊆ Twist.keptSet t) :
    long t (reals ⁻¹' s) = share t * ((Twist.base t (Twist.wide t))⁻¹ * Twist.base t s) := by
  have a : Twist.wide t ∩ s ⊆ Set.univ.pi (spare t) := fun w hw j _ => by
    unfold spare
    split_ifs
    exacts [trivial, (h hw.2).1 j]
  have b : Twist.base t (Twist.wide t ∩ s) = Twist.base t s :=
    le_antisymm (measure_mono Set.inter_subset_right) (measure_mono_ae ((kept_wide t).mono fun w c d => ⟨c (h d), d⟩))
  rw [(long_reals t).measure_preimage m.nullMeasurableSet, cond_apply (measurableSet_wide t), even_wide,
    ← Measure.restrict_eq_self _ a, restrict_spare, Measure.smul_apply, smul_eq_mul, b, mul_left_comm]

theorem stay_eq : stay = ∏ t, share t * ((Twist.base t (Twist.wide t))⁻¹ * Twist.base t (Twist.keptSet t)) := by
  have := long_prob
  rw [stay, show {g : Fin 257 → Normals | Stays fun t => words (g t)} = Set.univ.pi fun t => reals ⁻¹' Twist.keptSet t from
    Set.ext fun g => ⟨fun h t _ => h t, fun h t => h t trivial⟩, Measure.pi_pi]
  exact prod_congr rfl fun t _ => long_kept t (measurableSet_kept t) subset_rfl

theorem le_share : ENNReal.ofReal (1 - 129 * 257 / 2 ^ 36) ≤ ∏ t, share t := by
  have a : ∀ t j, ENNReal.ofReal (1 + -(1 / 2 ^ 36)) ≤ Twist.unit (spare t j) := fun t j => by
    unfold spare
    split_ifs
    · rw [measure_univ]; exact ENNReal.ofReal_le_one.2 (by norm_num)
    · rw [← compl_compl Twist.big, prob_compl_eq_one_sub Twist.measurableSet_big.compl, Twist.unit_small, ← sub_eq_add_neg,
        ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine le_trans ?_ (prod_le_prod' fun t _ => prod_le_prod' fun j _ => a t j)
  rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (one_add_mul_le_pow (by norm_num) _))
  norm_num

theorem le_stay : .ofReal 0.9999 ≤ stay := by
  have := Twist.wide_prob Twist.wordLaw Twist.idealLaw
  have p := Twist.price.2.1 (Set.univ.pi Twist.keptSet)
  rw [Measure.smul_apply, Measure.pi_pi, Measure.pi_pi, smul_eq_mul,
    prod_eq_one fun t _ => cond_apply_self (Twist.price.1 t) (measure_ne_top _ _)] at p
  have q : ∏ t, (Twist.base t)[|Twist.wide t] (Twist.keptSet t) ≤
      ∏ t, (Twist.base t (Twist.wide t))⁻¹ * Twist.base t (Twist.keptSet t) := prod_le_prod' fun t _ => by
    rw [cond_apply (measurableSet_wide t)]; exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
  have e : (2 : ℝ) ^ (-21.5 : ℝ) ≤ 2⁻¹ ^ 21 := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [stay_eq, prod_mul_distrib]
  refine (mul_one _).symm.trans_le ((mul_le_mul_right p _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul' (le_trans (ENNReal.ofReal_le_ofReal ?_) le_share) q
  norm_num at e ⊢; linarith
end Pairs
open Pairs

theorem flat : Flat := by
  have := long_prob
  refine ⟨le_stay, prob_le_one, fun ω => ?_⟩
  have m : ∀ t, MeasurableSet (Twist.words ⁻¹' {ω t}) := fun t => Twist.measurable_words (measurableSet_singleton _)
  have e : {g : Fin 257 → Normals | (fun t => words (g t)) = ω ∧ Stays ω} =
      Set.univ.pi fun t => reals ⁻¹' (Twist.keptSet t ∩ Twist.words ⁻¹' {ω t}) := Set.ext fun g =>
    ⟨fun ⟨a, b⟩ t _ => by subst a; exact ⟨b t, rfl⟩, fun h => by
      obtain rfl : (fun t => words (g t)) = ω := funext fun t => (h t trivial).2
      exact ⟨rfl, fun t => (h t trivial).1⟩⟩
  rw [e, Measure.pi_pi, stay_eq]
  refine Eq.trans ?_ (congrArg _ (indep_apply Spec.kept ω).symm)
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  rw [long_kept t ((measurableSet_kept t).inter (m t)) Set.inter_subset_left, ← cond_mul_eq_inter (measurableSet_kept t),
    ← Measure.map_apply Twist.measurable_words (measurableSet_singleton _), Twist.keptLaw t (Twist.price.1 t),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  ring

end Glaze.Game.Heavy
