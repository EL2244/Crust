import Moulin.Statement.SplitRate
import Moulin.Statement.Acceptance
import Moulin.Proof.Select
import Moulin.Proof.Acceptance
/-! # How often a lock opens: the split exists, and it passes no more often than four rounds -/
noncomputable section
namespace Moulin.SplitRate.Witness
open Common Finset Classical

/-- The two sets form a split. -/
def Exists : Prop := ∀ ρ ∈ [Row.small, Row.large], ∃ D : Verdict.Split ρ 2, D.opens = Select.Opens ρ
/-- The public three-round rate is at most that of four rounds, in the mean. -/
def Below : Prop := ∀ ρ ∈ [Row.small, Row.large], publicMean ρ ≤ Acceptance.publicMean ρ

theorem «exists» : Exists := fun ρ h => (Select.split ρ h).1
theorem below : Below := fun ρ h => by
  obtain ⟨D, e⟩ := «exists» ρ h
  have d0 : 0 < density := (mul_pos_iff_of_pos_left Acceptance.scale_pos).1 (lt_of_lt_of_le (by norm_num) Acceptance.density_ge)
  refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  rw [publicChance, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ d0.le
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have lt : (v - y).val / 2 ^ 37 < 120 := by have := ZMod.val_lt (v - y); unfold P at this; omega
  have inside (d) (c : Select.Opens ρ v d ((v - y).val / 2 ^ 37)) : Accepts ρ v (v - y) := D.inside v d _ lt (e ▸ c)
  rw [Fin.sum_univ_two]
  by_cases a : Select.Opens ρ v 0 ((v - y).val / 2 ^ 37) <;> by_cases b : Select.Opens ρ v 1 ((v - y).val / 2 ^ 37)
  · exact absurd (D.apart v 0 1 _ (e ▸ a) (e ▸ b)) (by decide)
  · rw [if_pos a, if_neg b, if_pos (inside _ a), add_zero]
  · rw [if_neg a, if_pos b, if_pos (inside _ b), zero_add]
  · rw [if_neg a, if_neg b, add_zero]; positivity
end Moulin.SplitRate.Witness
