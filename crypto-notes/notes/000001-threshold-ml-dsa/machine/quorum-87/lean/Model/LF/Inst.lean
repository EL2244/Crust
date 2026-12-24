import Model.LF.Layer
import Model.Lighter.Blk
import Model.Lighter.ConvN
import Model.Lighter.Smooth
import Model.Lighter.GaNum
/-! The premises hold at order 1537, and their figures. -/
namespace E2E.Fig
open Skel Lighter
set_option exponentiation.threshold 40000

noncomputable def a1025 : AnaL := ⟨⟨⟨fun R => R.sim p87p, simMask 3840, simMask 86⟩, 1536, 7 / (10 * 2 ^ 321), 1 + 2725 / (10 * 2 ^ 59),
  1 + 1 / 2 ^ 81, 1 / 2 ^ 1000, 1 + 1 / 2 ^ 19, 2 ^ 31, level87.bad 69000 7000⟩⟩
attribute [local irreducible] simMask masked Level.matLaw Level.flat Row.sim Row.rounded Level.bad in
theorem holds1025 : a1025.Holds :=
  ⟨fun R hR => by rw [List.mem_singleton.1 hR]; exact blockA87p, smooth87.1, fun R hR => by rw [List.mem_singleton.1 hR]; exact flat87p,
   convN.1, convN.2, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩
theorem C_le {n : Nat} (h : n ≤ 2 ^ 62) : a1025.C n ≤ ((1536 : Nat) + 1 : Rat) * (34 / 25) ^ 1536 * (3 / 2 / 2 ^ 260) := by
  have f1 : ((1 + 1 / 2 ^ 81 : Rat) ^ 32) ^ (1536 + 1) ≤ 1 + 2 * ((32 * (1536 + 1) : Nat) * (1 / 2 ^ 81)) := by
    rw [← pow_mul']; exact F_pow (by decide +kernel)
  have f0 : (1 : Rat) ≤ ((1 + 1 / 2 ^ 81 : Rat) ^ 32) ^ (1536 + 1) := one_le_pow (one_le_pow (by decide +kernel) _) _
  have r1 : (1 : Rat) ≤ 1 + 2725 / (10 * 2 ^ 59) := by decide +kernel
  have r0 : (0 : Rat) ≤ 1 + 2725 / (10 * 2 ^ 59) := by decide +kernel
  have z : (1 + 2 * ((32 * (1536 + 1) : Nat) * (1 / 2 ^ 81)) : Rat) * (1 + 2725 / (10 * 2 ^ 59)) ≤ 1 + 273 / 2 ^ 59 := by decide +kernel
  show (1 + 1 / 2 ^ 19 : Rat) * 2 ^ 31 * (((1 + 1 / 2 ^ 81 : Rat) ^ 32) ^ (1536 + 1) * (1 + 2725 / (10 * 2 ^ 59))) ^ (n / 8) ≤ _
  generalize ((1 + 1 / 2 ^ 81 : Rat) ^ 32) ^ (1536 + 1) = F at *
  have o : 1 ≤ F * (1 + 2725 / (10 * 2 ^ 59)) := by
    have := mul_le_mul' f0 r1 (by decide) (by decide)
    rwa [Rat.one_mul] at this
  have p := pow_two_stage (n0 := 2 ^ 44) (n1 := 2 ^ 15) (z := 273 / 2 ^ 59) (w := 32768 / 32495) (Rat.le_trans (by decide) o)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right f1 r0) z) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m := pow_le_pow_right o (show n / 8 ≤ 2 ^ 44 * 2 ^ 15 by omega)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans m p) (by decide +kernel)) (by decide +kernel)
theorem δ_le {n q : Nat} (h : n ≤ 2 ^ 62) (hq : q ≤ 2 ^ 255) : a1025.δ n q + 3 / 2 / 2 ^ 260 ≤ 1 / 2 ^ 259 + 2 * overH q := by
  have f1 : (1 + 1 / 2 ^ 81 : Rat) ^ 32 ≤ 1 + 2 * ((32 : Nat) * (1 / 2 ^ 81)) := F_pow (by decide +kernel)
  have f0 : (0 : Rat) ≤ (1 + 1 / 2 ^ 81 : Rat) ^ 32 := Rat.pow_nonneg (by decide +kernel)
  unfold AnaL.δ
  rw [if_pos ⟨by omega, hq⟩]
  show (1 / 2 ^ 1000 : Rat) + 1 / 2 ^ 5000 + (n / 8 : Nat) * ((1 + 1 / 2 ^ 81 : Rat) ^ 32 * (7 / (10 * 2 ^ 321))) + (1 / 2 ^ 300 + 2 * overH q) + _ ≤ _
  have d0 : (0 : Rat) ≤ 7 / (10 * 2 ^ 321) := by decide +kernel
  have a := mul_le_mul' (Rat.natCast_le_natCast.2 (show n / 8 ≤ 2 ^ 59 by omega)) (Rat.mul_le_mul_of_nonneg_right f1 d0) Rat.natCast_nonneg
    (Rat.mul_nonneg f0 d0)
  have c : (1 / 2 ^ 1000 : Rat) + 1 / 2 ^ 5000 + ((2 ^ 59 : Nat) : Rat) * ((1 + 2 * ((32 : Nat) * (1 / 2 ^ 81))) * (7 / (10 * 2 ^ 321))) +
      1 / 2 ^ 300 + 3 / 2 / 2 ^ 260 ≤ 1 / 2 ^ 259 := by decide +kernel
  exact shiftH (Rat.le_trans (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (Rat.add_le_add_left.2 a))) c)
end E2E.Fig
