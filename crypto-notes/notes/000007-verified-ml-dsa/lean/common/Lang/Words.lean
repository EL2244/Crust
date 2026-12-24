import Lang.Arrays
/-! Lemmas on bits, bounds and masks. -/
namespace MlDsa.Lang
variable {a b n k L H D M : Nat} {p q : Prop} [Decidable p] [Decidable q]

/-! Bits -/
theorem bit_def : bit p = if p then 1 else 0 := rfl
theorem bit_congr (h : p ↔ q) : bit p = bit q := by by_cases hp : p <;> simp [bit, hp, ← h]
theorem eq_bit (h1 : p → a = 1) (h0 : ¬p → a = 0) : a = bit p := by by_cases hp : p <;> simp [bit, hp, h1, h0]
/-! Bounds -/
theorem and_lt_left (h : a < L) : a &&& b < L := Nat.lt_of_le_of_lt Nat.and_le_left h
theorem or_lt (hL : L = 2 ^ k) (ha : a < L) (hb : b < L) : a ||| b < L := by subst hL; exact Nat.or_lt_two_pow ha hb
theorem xor_lt (hL : L = 2 ^ k) (ha : a < L) (hb : b < L) : a ^^^ b < L := by subst hL; exact Nat.xor_lt_two_pow ha hb
theorem lim_eq (w : W) : w.lim = 2 ^ w.bits := by cases w <;> rfl
theorem lim_pos (w : W) : 0 < w.lim := by rw [lim_eq]; exact Nat.two_pow_pos _
theorem rotl_lt {w : W} (ha : a < w.lim) : rotl w a n < w.lim :=
  or_lt (lim_eq w) (Nat.mod_lt _ (lim_pos w)) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha)
theorem or_eq_zero : a ||| b = 0 ↔ a = 0 ∧ b = 0 := Nat.or_eq_zero_iff
theorem xor_eq_zero : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by rw [← Nat.xor_zero a, ← Nat.xor_self b, ← Nat.xor_assoc, h, Nat.zero_xor], fun h => by rw [h, Nat.xor_self]⟩
/-! Masks -/
theorem and_ones (hM : M = 2 ^ k - 1) (ha : a < 2 ^ k) : a &&& M = a := by
  rw [hM, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
theorem xor_ones (hM : M = 2 ^ k - 1) (ha : a < 2 ^ k) : a ^^^ M = M - a := by
  subst hM
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show 2 ^ k - 1 - a = 2 ^ k - (a + 1) by omega, Nat.testBit_two_pow_sub_succ ha]
  by_cases h : i < k
  · simp [h]
  · simp [h, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))]
end MlDsa.Lang
