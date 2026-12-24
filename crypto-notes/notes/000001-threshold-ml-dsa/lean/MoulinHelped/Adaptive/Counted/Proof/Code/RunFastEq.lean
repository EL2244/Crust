-- Counterpart under static corruption: `MoulinHelped.Proof.Game.Run.FastEq`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Base
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeVal0
import MoulinHelped.Proof.Game.Run.FastEq
open Moulin
namespace MoulinHelped.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof MoulinHelped.Run MoulinHelped.Adaptive.Run

theorem bit_eq (e : Fp) : bit e = bitF e := by rw [bit, half_eq]; rfl
theorem unroot3 (y : Fp) : (cubeRoot y)⁻¹ = y ^ 12815110198613 := by
  rcases eq_or_ne y 0 with rfl | e
  · rw [cubeRoot, zero_pow (by decide), inv_zero, zero_pow (by decide)]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [cubeRoot, ← pow_add]; exact ZMod.pow_card_sub_one_eq_one e
theorem third_eq : (omega - omega ^ 2)⁻¹ = (573881758233 : Fp) := inv_eq_of_mul_eq_one_right (by decide +kernel)
end MoulinHelped.Adaptive
