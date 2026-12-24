import Model.PC.Join
import Model.PC.PMain
import Model.PC.VMain
import Model.PC.W2
import Model.PC.Always
import Model.PE.Main
import Model.PR.Main
import Model.PP.Main
namespace E2E
open Skel
theorem fig146 {r Q t : Nat} {x : Rat} (ht : t ≤ 2 ^ 260) (h : x ≤ r * (1 / 2 ^ 249) + Q * (1 / 2 ^ 147 + t / 2 ^ 407)) :
    x ≤ r * (1 / 2 ^ 249) + Q * (1 / 2 ^ 146) := by
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 ht) (by decide +kernel : (0 : Rat) ≤ 1 / 2 ^ 407)
  have c : 1 / 2 ^ 147 + ((2 ^ 260 : Nat) : Rat) * (1 / 2 ^ 407) ≤ 1 / 2 ^ 146 := by decide +kernel
  have e : (t : Rat) / 2 ^ 407 = t * (1 / 2 ^ 407) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  have d : 1 / 2 ^ 147 + (t : Rat) / 2 ^ 407 ≤ 1 / 2 ^ 146 := by rw [e]; exact Rat.le_trans (Rat.add_le_add_left.2 a) c
  exact Rat.le_trans h (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left d Rat.natCast_nonneg))

end E2E
