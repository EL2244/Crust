import Pingo.Scores.Twist.Main
import Pingo.Scores.Witness.Honest
import Common.Tools.Renyi

/-! # The premises of lemma F hold together, and a control -/
noncomputable section
namespace Pingo.Scores.Witness
open MeasureTheory Finset Classical Common JointTest JointTest.Proof Pingo.Coin

/-- The printed strings give vectors, a part with a rest that is not zero lies on the scale 1 and passes the key check at a row,
and some matrix has even cosets. -/
theorem programs_met : ∃ _ : Nonempty KeptWords, Turns printed (fun w => vectors w.2) ∧ ∃ r ∈ rows, ∃ (x : Part) (A : Mat),
    (∀ p, x.rest p ≠ 0) ∧ OnScale r 1 x ∧ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A := by
  haveI := printedHolds.1
  obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
  refine ⟨this, printedTurns, row, part_passes.1, part, A, part_passes.2.1, ⟨fun j t => ?_, part_passes.2.2⟩, hA⟩
  simp only [scaledRest, part, Glaze.Witness.const, Int.cast_one, one_mul, div_one]
  split_ifs <;> norm_num

/-- The rounding of step 7 with no dither. -/
def bare (y : ℝ) : PMF ℤ := mix (even 0 1) fun w => pure (toGrid y w)

theorem bare_apply (y : ℝ) (n : ℤ) : bare y n = even 0 1 {w | toGrid y w = n} := by
  have m : Measurable (toGrid y) := measurable_const.add (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const)
  rw [bare, mix_apply _ (measurable_pure m), ← lintegral_indicator_one (s := {w | toGrid y w = n}) (m (measurableSet_singleton n))]
  refine lintegral_congr fun w => ?_
  show PMF.pure _ n = _
  simp only [PMF.pure_apply, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, eq_comm (a := n)]

/-- Control: with no dither, an error of `2⁻⁵⁷` units in the score has an infinite divergence. -/
theorem dither_needed : renyi 16384 (bare (2⁻¹ ^ 57)) (bare 0) = ⊤ := by
  by_contra h
  have d := Proof.delta_pos
  have f : ⌊(2⁻¹ ^ 57 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, by norm_num⟩
  have u : 0 < up (Int.fract (2⁻¹ ^ 57 : ℝ)) := by
    rw [Int.fract, f, Int.cast_zero, sub_zero]
    exact div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))) (sub_pos.2 (Real.one_lt_exp_iff.2 d))
  refine support_subset_of_renyi (by norm_num) h (show (1 : ℤ) ∈ _ from ?_) ?_
  · rw [PMF.mem_support_iff, bare_apply]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := Set.Iio (up (Int.fract (2⁻¹ ^ 57 : ℝ)))) fun w hw => ?_))
    · rw [even, ProbabilityTheory.cond_apply measurableSet_Ico]
      simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
      refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ico 0 (min 1 (up (Int.fract (2⁻¹ ^ 57 : ℝ))))) fun w hw =>
        ⟨⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩, hw.2.trans_le (min_le_right _ _)⟩)
      rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_pos.2 (lt_min one_pos u)
    · show toGrid _ w = 1
      rw [toGrid, f, if_pos (show w < _ from hw), zero_add]
  · rw [bare_apply, even, ProbabilityTheory.cond_apply measurableSet_Ico]
    refine mul_eq_zero_of_right _ (measure_mono_null (fun w hw => ?_) measure_empty)
    have := hw.2
    simp [toGrid, up, not_lt.2 hw.1.1] at this

end Pingo.Scores.Witness
