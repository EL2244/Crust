import Mathlib
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.PlanLine
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Classical

theorem lg_le {x n : ℕ} (h : x ≤ 2 ^ n) : Plan.lg x ≤ n := by
  by_contra hc
  exact absurd (Plan.two_pow_lt_of_lt_lg (not_le.1 hc)) (not_lt.2 h)
theorem cdiv_mul_le (x y : ℕ) : Plan.cdiv x y * y ≤ x + y := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
theorem cdiv_le (x y : ℕ) : Plan.cdiv x y ≤ x + y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [Plan.cdiv]
  · exact (Nat.le_mul_of_pos_right _ hy).trans (cdiv_mul_le x y)
theorem before_le_mul {size : ℕ → ℕ} {b : ℕ} (h : ∀ k, size k ≤ b) : ∀ N, Plan.before size N ≤ N * b
  | 0 => by simp [Plan.before]
  | N + 1 => by rw [Plan.before_succ, Nat.succ_mul]; exact Nat.add_le_add (before_le_mul h N) (h N)

end Gyre.Async.Base
