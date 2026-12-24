import Common.Tools.ChallengeUniform
import Common.Tools.ChallengeTie
import Common.Tools.StatDist
/-! # The distribution of the challenge

On 256 uniform bytes, SampleInBall runs out of bytes with chance below `2^-400`, and otherwise gives a uniform element of the
challenge set, which has more than `2^225` elements. -/
noncomputable section
namespace Common
open Classical Finset
open scoped ENNReal
set_option linter.constructorNameAsVariable false
theorem Challenge.ball_eq : Ball = Challenge.ball 49 := by unfold Ball Challenge.ball Challenge.weight; congr
attribute [local irreducible] Challenge.ball Ball Challenge.sampleInBall sampleInBall
namespace Challenge
theorem fail_small : failCount 248 (List.range' 207 49) * 2 ^ 400 ≤ 256 ^ 248 := by
  rw [failCount_eq_dp]; decide +kernel
/-- The stream of 256 bytes suffices. -/
def Suffices (o : Out) : Prop := sampleInBall (List.ofFn o) ≠ none
theorem Suffices.mem {o : Out} (h : Suffices o) : Common.sampleInBall o ∈ Ball := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
  rw [tie hc, ball_eq]; exact sampleInBall_mem hc
set_option maxRecDepth 4000 in
theorem mean_count (P : List Byte → Prop) :
    mean (unif Out) (fun o => ind (P (List.ofFn o))) = streamCount (8 + 248) P / 256 ^ 256 := by
  have e : ((Fintype.card Out : ℕ) : ℝ≥0∞) = 256 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [mean_unif, streamCount, card_filter, Nat.cast_sum, e]
  have s : ∀ f g : Out → ℝ≥0∞, f = g → (∑ o, f o) / 256 ^ 256 = (∑ o, g o) / 256 ^ 256 := fun _ _ h => by rw [h]
  exact s _ _ (funext fun o => by unfold ind; split_ifs <;> simp)
end Challenge
open Challenge

/-- The bytes run out with chance at most `2^-400`. -/
theorem runs_out : mean (unif Out) (fun o => ind ¬ Suffices o) ≤ 1 / 2 ^ 400 := by
  have := mean_count fun s => Challenge.sampleInBall s = none
  simp only [Suffices, ne_eq, not_not, this, count_fail]
  rw [ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm (2 ^ 400 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have h : 256 ^ 8 * failCount 248 (List.range' 207 49) * 2 ^ 400 ≤ 256 ^ 256 := by
    rw [mul_assoc, show 256 ^ 256 = 256 ^ 8 * 256 ^ 248 by rw [← pow_add]]
    exact Nat.mul_le_mul_left _ fail_small
  exact_mod_cast h
/-- The challenge has full weight but for that chance. -/
theorem challenge_not_mem_Ball : mean (unif Out) (fun o => ind (sampleInBall o ∉ Ball)) ≤ 1 / 2 ^ 400 :=
  (mean_mono _ fun _ _ => ind_mono (mt Suffices.mem)).trans runs_out
theorem card_Ball : #Ball = Nat.choose 256 49 * 2 ^ 49 := by rw [ball_eq, card_ball]
theorem le_card_Ball : 2 ^ 225 ≤ #Ball := by rw [card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem Ball_nonempty : Ball.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) le_card_Ball)
/-- Where the bytes suffice, each element of the challenge set has the same chance. -/
theorem mass_suffices {c : Fin 256 → ℤ} (hc : c ∈ Ball) :
    mean (unif Out) (fun o => ind (Suffices o ∧ sampleInBall o = c)) * #Ball = mean (unif Out) fun o => ind (Suffices o) := by
  have e (o : Out) : (Suffices o ∧ sampleInBall o = c) ↔ Challenge.sampleInBall (List.ofFn o) = some c :=
    ⟨fun ⟨h, e⟩ => by obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 h; rw [hc', ← tie hc', e],
      fun h => ⟨by rw [Suffices, h]; simp, tie h⟩⟩
  have h1 := mean_count fun s => Challenge.sampleInBall s = some c
  have h2 := mean_count fun s => Challenge.sampleInBall s ≠ none
  simp only [e]
  simp only [Suffices, h1, h2, count_success, count_some 248 (ball_eq ▸ hc), ball_eq]
  rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
theorem ballLaw_apply (c : Fin 256 → ℤ) : ballLaw c = mean (unif Out) fun o => ind (sampleInBall o = c) := by
  rw [← mean_ind_eq, ballLaw, PMF.monad_map_eq_map, mean_map]
/-- The challenge lies within `2^-400` of the uniform distribution on the challenge set. -/
theorem excess_ballLaw : excess (PMF.uniformOfFinset Ball Ball_nonempty) ballLaw ≤ 1 / 2 ^ 400 := by
  have hb0 : (#Ball : ℝ≥0∞) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
  set bad := mean (unif Out) fun o => ind ¬ Suffices o
  have point (c) : PMF.uniformOfFinset Ball Ball_nonempty c - ballLaw c ≤
      bad * PMF.uniformOfFinset Ball Ball_nonempty c := by
    by_cases hc : c ∈ Ball
    · rw [PMF.uniformOfFinset_apply_of_mem _ hc, tsub_le_iff_left, ballLaw_apply]
      have h1 : mean (unif Out) (fun o => ind (Suffices o ∧ sampleInBall o = c)) =
          (mean (unif Out) fun o => ind (Suffices o)) * (#Ball : ℝ≥0∞)⁻¹ := by
        rw [← mass_suffices hc, mul_assoc, ENNReal.mul_inv_cancel hb0 (by simp), mul_one]
      calc _ = ((mean (unif Out) fun o => ind (Suffices o)) + bad) * (#Ball : ℝ≥0∞)⁻¹ := by
            rw [mean_ind_add_not, one_mul]
        _ ≤ _ := by
            rw [add_mul, ← h1]
            exact add_le_add (mean_mono _ fun _ _ => ind_mono And.right) le_rfl
    · rw [PMF.uniformOfFinset_apply_of_notMem _ hc]; simp
  refine (ENNReal.tsum_le_tsum point).trans ?_
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  exact runs_out
theorem statDist_ballLaw : statDist ballLaw (PMF.uniformOfFinset Ball Ball_nonempty) ≤ 1 / 2 ^ 400 := by
  rw [statDist_comm]
  simpa using statDist_le_toReal (by simp) excess_ballLaw
/-- No challenge has a chance above `2^-225 + 2^-400`. -/
theorem ballLaw_le (c : Fin 256 → ℤ) : ballLaw c ≤ 1 / 2 ^ 225 + 1 / 2 ^ 400 := by
  have h := event_le_add_excess ballLaw (PMF.uniformOfFinset Ball Ball_nonempty) {c}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, excess_comm] at h
  refine h.trans (add_le_add ?_ excess_ballLaw)
  rw [PMF.uniformOfFinset_apply]
  split_ifs
  · rw [one_div]; exact ENNReal.inv_le_inv.2 (by exact_mod_cast le_card_Ball)
  · exact zero_le
end Common
