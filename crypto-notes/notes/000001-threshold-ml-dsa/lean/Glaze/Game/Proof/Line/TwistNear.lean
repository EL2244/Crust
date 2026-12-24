import Glaze.Game.Proof.Line.Plan
/-! # A plain twist: capped tries stand for the two rules of the stream -/
noncomputable section
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Spec
open Finset hiding image
open scoped ENNReal
variable {β : Type}

theorem retry_apart (p p' : PMF β) (ok : β → PMF Bool) (last : β) :
    ∀ n : ℕ, Common.excess (retry n p ok last) (retry n p' ok last) ≤ n * Common.excess p p'
  | 0 => (excess_self _).le.trans zero_le
  | n + 1 => by
    refine (excess_bind_le_add (tryBy p ok) (tryBy p' ok) (ε := n * Common.excess p p') fun o _ => ?_).trans ?_
    · cases o
      exacts [retry_apart p p' ok last n, (excess_self _).le.trans zero_le]
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add_right (excess_bind_left ..) _

theorem given_tries {p : PMF β} {test : β → Prop} {d : DecidablePred test} {a : ℝ≥0∞} (a0 : a ≠ 0) (h : a ≤ p.toOuterMeasure {b | test b})
    (n : ℕ) (last : β) : Common.excess (given p test) (retry n p (fun b => pure (@decide _ (d b))) last) ≤ (1 - a) ^ n := by
  obtain rfl : d = fun b => propDecidable (test b) := Subsingleton.elim ..
  exact given_near a0 h n last

/-- A pair whose first word is not small. -/
def largePair : PMF Words := given (Common.unif Words) fun x => 2 ^ 28 ≤ x.1.val

theorem large_eq : (Common.unif Words).toOuterMeasure {x | 2 ^ 28 ≤ x.1.val} = Pingo.Scores.Twist.unit Pingo.Scores.Twist.big := by
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete, ← Pingo.Scores.Twist.map_word, Measure.map_apply Pingo.Scores.Twist.measurable_word .of_discrete]
  rfl

theorem part_le (t : Fin 257) (j : Fin 129) {x : Words} (h : 2 ^ 28 ≤ x.1.val) : Pingo.Scores.Twist.part t j (Pingo.Scores.Twist.word ⁻¹' {x}) ≤ largePair x := by
  rw [largePair, given_apply (large_eq ▸ Pingo.Scores.Twist.unit_big_ne), if_pos h, large_eq, Pingo.Scores.Twist.part]
  split_ifs
  · rw [Pingo.Scores.Twist.unit_word]
    exact le_mul_of_one_le_right' (ENNReal.one_le_inv.2 prob_le_one)
  · rw [cond_apply Pingo.Scores.Twist.measurableSet_big, mul_comm, ← Pingo.Scores.Twist.unit_word]
    exact mul_le_mul_left (measure_mono Set.inter_subset_right) _

theorem kept_le (t : Fin 257) : Pingo.Scores.Twist.base t (Pingo.Scores.Twist.keptSet t) ≤
    (each 129 fun _ => largePair).toOuterMeasure {w | (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2} := by
  have e : Pingo.Scores.Twist.base t (Pingo.Scores.Twist.keptSet t) = (Pingo.Scores.Twist.base t).map Pingo.Scores.Twist.words {w | Pingo.Scores.Kept t w} :=
    (Measure.map_apply (s := {w | Pingo.Scores.Kept t w}) Pingo.Scores.Twist.measurable_words .of_discrete).symm
  rw [e, ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases c : Pingo.Scores.Kept t w
  · rw [Set.indicator_of_mem (s := {w | Pingo.Scores.Kept t w}) c, Set.indicator_of_mem (s := {w | (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2}) c.2,
      Measure.map_apply Pingo.Scores.Twist.measurable_words (measurableSet_singleton w),
      show Pingo.Scores.Twist.words ⁻¹' {w} = Set.univ.pi fun j => Pingo.Scores.Twist.word ⁻¹' {w j} from Set.ext fun x => funext_iff.trans (by simp [Pingo.Scores.Twist.words]),
      Pingo.Scores.Twist.base_eq, Measure.pi_pi, each_apply]
    exact prod_le_prod' fun j _ => part_le t j (c.1 j)
  · rw [Set.indicator_of_notMem (s := {w | Pingo.Scores.Kept t w}) c]
    exact zero_le

theorem keep_figures : ∀ t : Fin 257, 3 / 5 ≤ Pingo.Scores.Twist.keepLo (256 - t) := by decide +kernel

theorem often_kept (t : Fin 257) : ENNReal.ofReal (3 / 5) ≤ Pingo.Scores.Twist.base t (Pingo.Scores.Twist.keptSet t) := by
  refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ (Pingo.Scores.Twist.chances Pingo.Scores.Twist.wordLaw Pingo.Scores.Twist.idealLaw (Pingo.Scores.Twist.rule_of Pingo.Scores.Twist.pairErr) t).1)
  exact le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).2 (keep_figures t))

theorem kept_near (t : Fin 257) : Common.excess (Spec.kept t) (keptBy t) ≤ 2⁻¹ ^ 260 + 200 * (129 * (2⁻¹ ^ 36) ^ 8) := by
  refine (excess_triangle _ _ _).trans (add_le_add
    ((given_tries (by simp) ((often_kept t).trans (kept_le t)) 200 0).trans ?_) ((retry_apart _ _ _ _ 200).trans ?_))
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · refine mul_le_mul_right ((excess_each _ _ _).trans ?_) _
    refine (sum_le_card_nsmul _ _ _ fun j _ => given_tries Pingo.Scores.Twist.unit_big_ne large_eq.ge 8 0).trans ?_
    rw [← prob_compl_eq_one_sub Pingo.Scores.Twist.measurableSet_big, Pingo.Scores.Twist.unit_small, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem twistNear : TwistNear := by
  have e : Common.excess (indep Spec.kept) (each 257 keptBy) ≤ 2⁻¹ ^ 240 := by
    rw [indep_eq_each]
    refine (excess_each _ _ _).trans ((sum_le_card_nsmul _ _ _ fun t _ => kept_near t).trans ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    norm_num
  exact (excess_bind_left _ _ _).trans e

end Glaze.Game.Line
