-- Counterpart under static corruption: `MoulinMajority.Proof.RunFastEq`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Base
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeVal0
import MoulinMajority.Proof.RunFastEq
open Moulin
namespace MoulinMajority.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof MoulinMajority.Run MoulinMajority.Adaptive.Run

theorem bit_eq (e : Fp) : bit e = bitF e := by rw [bit, half_eq]; rfl
theorem unroot3 (y : Fp) : (cubeRoot y)⁻¹ = y ^ 12815110198613 := by
  rcases eq_or_ne y 0 with rfl | e
  · rw [cubeRoot, zero_pow (by decide), inv_zero, zero_pow (by decide)]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [cubeRoot, ← pow_add]; exact ZMod.pow_card_sub_one_eq_one e
theorem third_eq : (omega - omega ^ 2)⁻¹ = (573881758233 : Fp) := inv_eq_of_mul_eq_one_right (by decide +kernel)
end MoulinMajority.Adaptive
