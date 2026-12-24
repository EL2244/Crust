import Mathlib
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Statement.Plan.Numbering
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Classical

theorem cdiv_le_of {x y X : ℕ} (h : x ≤ y * X) : Plan.cdiv x y ≤ X := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [Plan.cdiv]
  · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hy).2 ?_)
    rw [Nat.succ_mul, Nat.mul_comm X y]
    omega
theorem cdiv_le_self (x y : ℕ) : Plan.cdiv x y ≤ x := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [Plan.cdiv]
  · exact cdiv_le_of (Nat.le_mul_of_pos_left _ hy)

end Gyre.Async.Base
