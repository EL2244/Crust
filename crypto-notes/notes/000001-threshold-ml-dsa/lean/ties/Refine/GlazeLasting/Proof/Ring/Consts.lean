import Refine.GlazeLasting.Statement.Ring
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # The constants of ring.rs -/
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Rust glaze_lasting _root_.Glaze.Lasting.Witness
open MoulinUnaided.Ring (big big_three)

theorem cast_mod (a b : ℕ) (h : a % Q = b % Q) : (a : ZQ) = b := (ZMod.natCast_eq_natCast_iff' a b Q).2 h
theorem psi_eq : psi = (1180628726240342629682093273830910761442 : ℕ) := by
  have := powMod_eq Q 160 5 ((Q - 1) / 512) 1 (by decide +kernel)
  rw [show powMod Q 160 5 ((Q - 1) / 512) 1 = 1180628726240342629682093273830910761442 by decide +kernel] at this
  rw [this, psi]; simp
theorem psi_half : psi ^ 256 = -1 := by
  rw [psi_eq, ← Nat.cast_pow, eq_neg_iff_add_eq_zero, ← Nat.cast_one (R := ZQ), ← Nat.cast_add, ← Nat.cast_zero (R := ZQ)]
  exact cast_mod _ _ (by decide +kernel)
theorem psi_ne : psi ≠ 0 := fun h => by have := psi_half; rw [h] at this; simp at this
theorem chi_half : psi⁻¹ ^ 256 = -1 := by rw [inv_pow, psi_half, inv_neg, inv_one]
theorem of_three (a b c : U64) (h : c.val < 2 ^ 63) : ((big (Array.make 3#usize [a, b, c]) : ℤ) : ZQ) = (a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val : ℕ) := by
  rw [big_three, if_pos h]; push_cast; ring
theorem psi_val : ((big ring.PSI : ℤ) : ZQ) = psi := by
  unfold ring.PSI; rw [of_three _ _ _ (by decide), psi_eq]; exact cast_mod _ _ (by decide +kernel)
theorem over_psi_val : ((big ring.OVER_PSI : ℤ) : ZQ) = psi⁻¹ := by
  unfold ring.OVER_PSI; rw [of_three _ _ _ (by decide), psi_eq]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ZQ)]; exact cast_mod _ _ (by decide +kernel)
theorem over_n_val : ((big ring.OVER_N : ℤ) : ZQ) = 256⁻¹ := by
  unfold ring.OVER_N; rw [of_three _ _ _ (by decide)]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [show (256 : ZQ) = (256 : ℕ) by norm_num, ← Nat.cast_mul, ← Nat.cast_one (R := ZQ)]; exact cast_mod _ _ (by decide +kernel)
theorem over_p_val : ((big ring.OVER_P : ℤ) : ZQ) = ((Moulin.P : ℕ) : ZQ)⁻¹ := by
  unfold ring.OVER_P; rw [of_three _ _ _ (by decide)]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ZQ)]; exact cast_mod _ _ (by decide +kernel)
end Refine.GlazeLasting.Ring
