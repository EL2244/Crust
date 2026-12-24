import Rust.Proof.Math.Defs

/-! A 64-bit word and its eight bytes. -/

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem asU8_and (x : u64) : asU 8 ((x &&& 0xff#64).toNat : Int) = x.setWidth 8 := by
  rw [asU_toNat_eq]
  · ext i hi; interval_cases i <;> simp
  · rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem asU8_top (x : u64) : asU 8 ((x >>> 56).toNat : Int) = (x >>> 56).setWidth 8 :=
  asU_toNat_eq _ _ (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega)

omit [Unspecified] in
theorem join_le (v : u64) : v = (v.setWidth 8).setWidth 64 ||| ((v >>> 8).setWidth 8).setWidth 64 <<< 8 |||
    ((v >>> 16).setWidth 8).setWidth 64 <<< 16 ||| ((v >>> 24).setWidth 8).setWidth 64 <<< 24 |||
    ((v >>> 32).setWidth 8).setWidth 64 <<< 32 ||| ((v >>> 40).setWidth 8).setWidth 64 <<< 40 |||
    ((v >>> 48).setWidth 8).setWidth 64 <<< 48 ||| ((v >>> 56).setWidth 8).setWidth 64 <<< 56 := by
  ext i hi; interval_cases i <;> simp

omit [Unspecified] in
theorem join_be (v : u64) : ((v >>> 56).setWidth 8).setWidth 64 <<< 56 ||| ((v >>> 48).setWidth 8).setWidth 64 <<< 48 |||
    ((v >>> 40).setWidth 8).setWidth 64 <<< 40 ||| ((v >>> 32).setWidth 8).setWidth 64 <<< 32 |||
    ((v >>> 24).setWidth 8).setWidth 64 <<< 24 ||| ((v >>> 16).setWidth 8).setWidth 64 <<< 16 |||
    ((v >>> 8).setWidth 8).setWidth 64 <<< 8 ||| (v.setWidth 8).setWidth 64 = v := by
  ext i hi; interval_cases i <;> simp

theorem asU64_lit (k : Nat) (h : k < 2 ^ 64) : (asU 64 (k : Int)).toNat = k := by
  have := asU64_toNat k (by omega) (by omega); omega

end FrodoAsm.Verus.Kem
