import Rime.Estimates.Repair.Proof.Costs.Key
import Rime.Estimates.Repair.Proof.Costs.OneSpec
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
theorem under' {π : Bound.Route} (hp : Weighed π) : Under π := fun G b c d h => by
  have u := Nat.mul_le_mul_left b (load_small (hp.width G).2); have v := Nat.mul_le_mul_left c (work_small (hp.width G).2)
  have x := Nat.mul_le_mul_left d (take_small (hp.width G).2)
  have w := Nat.mul_le_mul_right (keyed G) h
  rw [Nat.mul_left_comm] at u v x
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at w
  rw [single, Nat.mul_assoc]; omega
end Rime.Estimates.Repair.Costs
