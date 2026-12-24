import Calls.Types
import Model.Smooth.Cond5
import Calls.Num
import Model.PF.Prod
/-! Reading bytes, least significant first, as a number. -/
namespace Threshold.Num
open Skel Vecs Classical
open E2E
open Skel.Dist
noncomputable section

theorem le_cons (x : Nat) (l : List Nat) (w : Nat) : le (x :: l) 0 (w + 1) = x + 256 * le l 0 w := by
  induction w with
  | zero => simp [le]
  | succ w ih =>
    rw [le, ih, le, Nat.zero_add, Nat.zero_add, List.getD_cons_succ, Nat.pow_succ, Nat.mul_add, Nat.add_assoc,
      ← Nat.mul_assoc, Nat.mul_comm 256 (_ * _)]
end
end Threshold.Num
