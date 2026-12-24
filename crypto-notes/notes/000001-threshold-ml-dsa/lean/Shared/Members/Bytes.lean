import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Games.Bridge.Spec
import Shared.Members.Game
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
namespace Shared.Games.Roster
open Classical Finset Function
open Shared.Games.Groups (le put)

theorem le_succ (n k : ℕ) : le (n + 1) k = Fin.ofNat 256 k :: le n (k / 256) := by
  simp only [le, List.ofFn_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
  congr 1; congr 1; funext i; rw [Nat.div_div_eq_div_mul]
theorem number_cons (a : Fin 256) (x : Bytes) : number (a :: x) = a.val + 256 * number x := by
  simp [number, Nat.ofDigits_cons]
theorem number_le (n k : ℕ) : number (le n k) = k % 256 ^ n := by
  induction n generalizing k with
  | zero => simp [le, number, Nat.mod_one]
  | succ n ih =>
    rw [le_succ, number_cons, ih, Fin.val_ofNat, pow_succ', Nat.mod_mul]

end Shared.Games.Roster
