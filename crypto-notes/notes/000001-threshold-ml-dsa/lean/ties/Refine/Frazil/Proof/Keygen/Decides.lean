import Refine.Frazil.Proof.Keygen.Compare
import Refine.Frazil.Proof.Keygen.Pure
/-! # The trees decide the key test -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Classical
open Refine.SeedEngine (q)
open Refine.SeedEngine.Large (P Fp)

theorem number_bits (x : ℕ) : ∀ w, numberOf (bitsOf w x) = (x % 2 ^ w : ℕ)
  | 0 => by simp [numberOf, bitsOf, Nat.mod_one]
  | w + 1 => by
    have ih := number_bits x w
    rw [bitsOf] at ih
    rw [bitsOf, List.range_succ, List.map_append, List.map_singleton, numberOf_snoc, ih, List.length_map, List.length_range,
      Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases x.testBit w <;> simp
theorem bits_joined {c x : ℕ} (hx : x < 2 ^ 40) : bitsOf 40 x ++ bitsOf 9 c = bitsOf 49 (2 ^ 40 * c + x) := by
  rw [bitsOf, bitsOf, bitsOf, show 49 = 40 + 9 from rfl, List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => by rw [Nat.testBit_two_pow_mul_add _ hx, if_pos (List.mem_range.1 hi)]
  · exact List.map_congr_left fun i _ => by
      rw [Function.comp, Nat.testBit_two_pow_mul_add _ hx, if_neg (show ¬ 40 + i < 40 by omega), Nat.add_sub_cancel_left]

theorem decides_holds : Decides := by
  intro bits i n c x Y y hc hx h1 h2 R D result
  have hP : P < 2 ^ 49 := by norm_num [P, q]
  have lt : 2 ^ 40 * c + x < P := by norm_num [P, q] at hx ⊢; omega
  have e : maskBits bits i n = bitsOf 49 (2 ^ 40 * c + x) := by rw [maskBits, h1, h2, bits_joined hx]
  have hR : R.val = 2 ^ 40 * c + x := by
    rw [show R = _ from e ▸ number_bits _ 49, Nat.mod_eq_of_lt (lt.trans hP), ZMod.val_cast_of_lt lt]
  have res : ∀ z < 2 ^ 49, result z = if R.val < z then 1 else 0 := fun z hz => by
    have := compares_holds.2.1 49 6 (2 ^ 40 * c + x) z (by norm_num) (by norm_num) (lt.trans hP) hz
    rw [← e, ← hR] at this
    obtain ⟨a, ha, ea⟩ := List.map_eq_singleton_iff.1 this
    simp only [result, ha]
    exact ea
  have d : D < P := ZMod.val_lt _
  have d' : (Y + R - y).val < P := ZMod.val_lt _
  refine ⟨hR, ?_⟩
  rw [res _ (by norm_num [P, q] at d ⊢; omega), res _ (d'.trans hP)]
  exact compares_holds.2.2 Y y R

end Refine.Frazil.Keygen.Proof
