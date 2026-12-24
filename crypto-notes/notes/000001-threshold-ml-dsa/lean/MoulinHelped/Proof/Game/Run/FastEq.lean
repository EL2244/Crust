import MoulinHelped.Model.Program
import MoulinHelped.Proof.Game.Run.CodePow
import MoulinHelped.Proof.Game.Run.Fast
open Moulin
namespace MoulinHelped
open Finset Shared.Games Moulin.Proof MoulinHelped.Run

theorem half_eq : (2 : Fp)⁻¹ = halfP := inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem inv256_eq : (256 : Fp)⁻¹ = inv256P := inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem psi_eq : psi = psiP := by
  unfold psi; rw [← powF_eq 64 _ _ (by norm_num)]; decide +kernel
theorem psiInv_eq : psi⁻¹ = psiInvP := by rw [psi_eq]; exact inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem bit_eq (e : Fp) : bit e = bitF e := by rw [bit, half_eq]; rfl
theorem unroot3 (y : Fp) : (cubeRoot y)⁻¹ = y ^ 12815110198613 := by
  rcases eq_or_ne y 0 with rfl | e
  · rw [cubeRoot, zero_pow (by decide), inv_zero, zero_pow (by decide)]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [cubeRoot, ← pow_add]; exact ZMod.pow_card_sub_one_eq_one e
theorem third_eq : (omega - omega ^ 2)⁻¹ = (573881758233 : Fp) := inv_eq_of_mul_eq_one_right (by decide +kernel)
end MoulinHelped
