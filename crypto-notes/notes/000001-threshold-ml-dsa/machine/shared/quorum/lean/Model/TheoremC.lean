import Model.PC.Join
import Model.PC.PMain
import Model.PC.VMain
import Model.PC.W2
import Model.PC.Always
import Model.PE.Main
import Model.PR.Main
import Model.PP.Main
set_option exponentiation.threshold 400
namespace E2E
open Skel
theorem tie_mono {r Q t a : Nat} {x : Rat} (ht : t ≤ a) (h : x ≤ r * (1 / 2 ^ 384) + Q * (1 / 2 ^ 258 + t / 2 ^ 407)) :
    x ≤ r * (1 / 2 ^ 384) + Q * (1 / 2 ^ 258 + a / 2 ^ 407) := by
  have d : (t : Rat) / 2 ^ 407 ≤ a / 2 ^ 407 := by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 ht) (by decide +kernel)
  exact Rat.le_trans h (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 d) Rat.natCast_nonneg))

end E2E
