import JointTest.Proof.Share.Plan
/-! # Powers of `W` in the Laguerre forms -/
namespace JointTest.Share
open Finset

theorem wicks : Wick := by
  intro μ h E
  rw [← Nat.range_succ_eq_Iic]
  interval_cases μ <;> simp only [W, wick, herm, sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ] <;>
    norm_num [Nat.choose, Nat.factorial] <;> ring

end JointTest.Share
