import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Statement.Sumcheck.Error
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Classical

instance : _root_.Fact (Nat.Prime q) := ⟨by norm_num⟩

theorem epsNum_le (n f t : ℕ) : Luck.epsNum n f t ≤ 28 * (t + min f (n - t)) ^ 2 * 2 ^ (f + min f (n - t) + 1) := by
  unfold Luck.epsNum
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

end Gyre.Async.Base
