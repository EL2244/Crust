import Lang.Arrays
/-! More lemmas on bits, masks and signed words. -/
namespace Threshold.Lang
variable {x y : Int} {a b n k L H D M : Nat} {p q : Prop} [Decidable p] [Decidable q]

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
/-- 0 -% b, for a bit b. -/
theorem mask_bit (hL : 1 < L) : (0 + L - bit p) % L = if p then L - 1 else 0 := by
  by_cases hp : p
  · rw [bit_pos hp, if_pos hp, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [bit_neg hp, if_neg hp]; simp
theorem and_mask (hL : L = 2 ^ k) (ha : a < L) : a &&& (if p then L - 1 else 0) = if p then a else 0 := by
  subst hL; split
  · exact and_ones rfl ha
  · simp
/-! Signed words -/
theorem enc_congr (h : x % L = y % L) : enc L x = enc L y := by unfold enc; rw [h]
theorem enc_zero : enc L 0 = 0 := by simp [enc]
theorem enc_natMod : enc L (a : Int) = a % L := by unfold enc; rw [← Int.natCast_emod, Int.toNat_natCast]
theorem enc_mod (hL : 0 < L) : enc L x % L = enc L x := Nat.mod_eq_of_lt (enc_lt hL)
theorem enc_toNat (h0 : 0 ≤ x) (h : x < L) : enc L x = x.toNat := by have := enc_nonneg h0 h; omega
theorem enc_add_nat (hL : 0 < L) : (enc L x + a) % L = enc L (x + a) := by
  rw [← enc_add hL, enc_natMod, Nat.add_mod_mod]
theorem nat_sub_nat (hb : b ≤ L) : (a + L - b) % L = enc L (a - b) := by
  rw [← enc_natMod]
  apply enc_congr
  rw [Int.natCast_sub (by omega), Int.natCast_add, show (a : Int) + L - b = a - b + L by omega, Int.add_emod_right]
theorem nat_sub_enc (hL : 0 < L) : (a + L - enc L y) % L = enc L (a - y) := by
  rw [nat_sub_nat (Nat.le_of_lt (enc_lt hL))]
  apply enc_congr
  rw [enc_cast hL, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
theorem neg_enc (hL : 0 < L) : (0 + L - enc L y) % L = enc L (-y) := by rw [nat_sub_enc hL]; simp
/-- A bias makes the value a natural number. -/
theorem enc_bias (h1 : -(a : Int) ≤ x) (h2 : x + a < L) : (enc L x + a) % L = (x + a).toNat := by
  rw [enc_add_nat (by omega), enc_toNat (by omega) h2]
/-- Negation under a mask. -/
theorem enc_negIf (hL : L = 2 ^ k) : ((enc L x ^^^ if p then L - 1 else 0) + L - if p then L - 1 else 0) % L =
    enc L (if p then -x else x) := by
  have h0 : 0 < L := hL ▸ Nat.two_pow_pos k
  have hx := enc_lt (z := x) h0
  split
  · rw [xor_ones (k := k) (by rw [hL]) (hL ▸ hx), ← neg_enc h0]; congr 1; omega
  · rw [Nat.xor_zero, Nat.sub_zero, Nat.add_mod_right, enc_mod h0]
end Threshold.Lang
