import LargeTables.Statement.ToStandard
import MoulinTables.Proof.ToStandard
/-! # The end term carried on to the standard -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset
open Fips204 (Target FromKeyOnly KeyOnlySize)
open MoulinTables (step_le bits_pos smooth_nonneg)

theorem endAtStandard (join : FromKeyOnly) : EndAtStandard := fun τ _ C Q A q _ _ c =>
  have j := join τ (forger C Q A) q c
  ⟨add_le_add j.1 le_rfl, j.2⟩
theorem Run.stepSize (size : KeyOnlySize) (τ : Target) {h w : ℕ} (b : h ≤ 2 ^ 128) : Run.StepSize τ (h + 544 * w) w :=
  ⟨fun c => have l : h + 544 * w ≤ 2 ^ 128 + 2 ^ 110 := by omega
    ⟨l, step_le size τ l (by norm_num)⟩,
   fun c => have l : h + 544 * w ≤ 545 * 2 ^ 128 := by omega
    ⟨l, step_le size τ l (by norm_num)⟩⟩
theorem Run.joinedToStandard (ends : EndAtStandard) (joined : Run.Joined) (work : Run.ForgerWork) : Run.JoinedToStandard := by
  intro τ p F X d C C' Q dealer P N h h' n m w a₁ a₂ a₃ a₄ a₅ a₆ asks m' B
  obtain ⟨-, u⟩ := joined p F X d C C' Q dealer P N h h' n m a₁ a₂ a₃ a₄ a₅ a₆
  obtain ⟨e, counts⟩ := ends τ p C Q B _ h (17 * m') fun k => (work p F X C C' Q h w k a₁).1 dealer P a₆.1 asks
  have z : 0 ≤ endTerm C Q B h (17 * m') := add_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) (bits_pos _).le)
  have f : 0 ≤ Run.Frame.factor dealer := by
    unfold Run.Frame.factor; split_ifs; exacts [zero_le_one, add_nonneg zero_le_one (bits_pos _).le]
  exact ⟨counts, u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z e (by norm_num)) (mul_nonneg (pow_nonneg smooth_nonneg _) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)) f))⟩
theorem Run.deployedToStandard (size : KeyOnlySize) (ends : EndAtStandard) (deployed : Run.Deployed) (work : Run.ForgerWork) : Run.DeployedToStandard := by
  intro τ p F X d C C' Q dealer P N h h' n m w a a₁ a₂ a₃ a₄ a₅ a₆ a₇ asks b₁ b₂ b₃ b₄ b₅ b₆ b₇ B q
  obtain ⟨-, u⟩ := deployed p F X d C C' Q dealer P N h h' n m a a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  obtain ⟨e, counts⟩ := ends τ p C Q B q h (17 * F.moves n m) fun k => (work p F X C C' Q h w k a₁).1 dealer P a₇.1 asks
  exact ⟨u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max e le_rfl) (Real.rpow_nonneg zero_le_two _))), counts,
    Run.stepSize size τ b₄⟩
theorem Run.allToTarget (size : KeyOnlySize) (ends : EndAtStandard) (deployed : Run.DeployedAll) (work : Run.ForgerWork) : Run.AllToTarget := by
  intro τ p F X d C C' Q k P N h h' n m w a a₁ a₂ a₃ a₄ a₅ a₆ a₇ asks b₁ b₂ b₃ b₄ b₅ b₆ m' q
  obtain ⟨-, u⟩ := deployed p F X d C C' Q k P N h h' n m a a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆
  have e (i) := ends τ p C Q _ q (h + 544 * m) (17 * m') fun key => (work p F X C C' Q h w key a₁).2 d k P i a₇.1 asks
  exact ⟨u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => max_le_max (e i).1 le_rfl)
    (Real.rpow_nonneg zero_le_two _))), fun i => (e i).2, Run.stepSize size τ b₄⟩
end LargeTables
