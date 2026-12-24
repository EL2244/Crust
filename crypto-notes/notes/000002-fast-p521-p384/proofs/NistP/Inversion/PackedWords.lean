import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise
import NistP.Inversion.PackedDefs

/-!
# What the instructions do to words that hold integers

Rewriting rules that move every instruction of the word programs inside `word`.
-/
namespace NistP.Inversion

theorem word_toNat (a : Int) : ((word a).toNat : Int) = a % 2 ^ 64 := by
  unfold word; rw [BitVec.toNat_ofInt]; omega

theorem word_congr {a b : Int} (h : (a - b) % 2 ^ 64 = 0) : word a = word b := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat b; omega

theorem word_toInt {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) : (word a).toInt = a := by
  have := word_toNat a
  rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega

theorem word_of_toNat (x : Word) : word x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat x.toNat; have := x.isLt; omega

theorem word_of_toInt (x : Word) : word x.toInt = x := BitVec.ofInt_toInt

theorem word_add (a b : Int) : word a + word b = word (a + b) := (BitVec.ofInt_add a b).symm
theorem word_neg (a : Int) : -word a = word (-a) := BitVec.ofInt_neg.symm
theorem word_mul (a b : Int) : word a * word b = word (a * b) := (BitVec.ofInt_mul a b).symm
theorem word_sub (a b : Int) : word a - word b = word (a - b) := by
  rw [BitVec.sub_eq_add_neg, word_neg, word_add, Int.sub_eq_add_neg]
theorem word_zero : word 0 = 0 := rfl
theorem word_one : word 1 = 1 := rfl
theorem word_ones : word (-1) = BitVec.allOnes 64 := rfl
theorem word_add_one (a : Int) : word a + 1 = word (a + 1) := word_add a 1
theorem word_sub_one (a : Int) : word a - 1 = word (a - 1) := word_sub a 1
theorem word_not (a : Int) : ~~~word a = word (-a - 1) := by
  rw [← word_sub_one, ← word_neg, BitVec.not_eq_neg_add]; rfl

theorem word_shl_one (a : Int) : word a <<< 1 = word (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (2 * a)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem word_shr_one (a : Int) : word a >>> 1 = word (a % 2 ^ 64 / 2) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a % 2 ^ 64 / 2)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem xor_word_zero (x : Word) : x ^^^ word 0 = x := by simp [word_zero]
theorem and_word_zero (x : Word) : x &&& word 0 = word 0 := by simp [word_zero]
theorem word_zero_and (x : Word) : word 0 &&& x = word 0 := by simp [word_zero]
theorem and_word_ones (x : Word) : x &&& word (-1) = x := by rw [word_ones, BitVec.and_allOnes]
theorem word_ones_and (x : Word) : word (-1) &&& x = x := by rw [word_ones, BitVec.allOnes_and]
theorem xor_word_ones (a : Int) : word a ^^^ word (-1) = word (-a - 1) := by
  rw [word_ones, BitVec.xor_allOnes, word_not]

theorem word_and_one (a : Int) : word a &&& 1 = word (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a % 2)
  rw [BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; omega

theorem word_xor_one (a : Int) : word a ^^^ word 1 = word (a + 1 - 2 * (a % 2)) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a + 1 - 2 * (a % 2))
  rw [BitVec.toNat_xor, show (word 1).toNat = 1 from rfl]
  rcases Nat.even_or_odd (word a).toNat with h | h
  · rw [Nat.xor_one_of_even h]; obtain ⟨k, hk⟩ := h; omega
  · rw [Nat.xor_one_of_odd h]; obtain ⟨k, hk⟩ := h; omega

theorem sar_word {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) (n : Nat) :
    sar (word a) n = word (a / 2 ^ n) := by
  rw [← word_of_toInt (sar _ _), sar, BitVec.toInt_sshiftRight, word_toInt h1 h2,
    Int.shiftRight_eq_div_pow]; norm_cast

theorem sar_one {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) : sar (word a) 1 = word (a / 2) := by
  simpa using sar_word h1 h2 1

theorem sar_63_neg {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 0) : sar (word a) 63 = word (-1) := by
  rw [sar_word h1 (by omega)]; congr 1; omega

theorem sar_63_nonneg {a : Int} (h1 : 0 ≤ a) (h2 : a < 2 ^ 63) : sar (word a) 63 = word 0 := by
  rw [sar_word (by omega) h2]; congr 1; omega

/-- A word with the top bit as bias: the sign mask is set for the upper half. -/
theorem sar_63_high {a : Int} (h1 : 2 ^ 63 ≤ a) (h2 : a < 2 ^ 64) : sar (word a) 63 = word (-1) := by
  rw [word_congr (b := a - 2 ^ 64) (by omega)]; exact sar_63_neg (by omega) (by omega)

theorem msb_word (a : Int) : (word a).msb = decide (2 ^ 63 ≤ a % 2 ^ 64) := by
  have := word_toNat a
  rw [BitVec.msb_eq_decide]; congr 1; apply propext; omega

theorem index_word (a : Int) : (((word a).toNat % 256 : Nat) : Int) = a % 256 := by
  have := word_toNat a; omega

/-- An index of 64 or more leaves the operand whole. -/
theorem bzhi_high {w : Nat} (hw : w ≤ 64) (x : BitVec w) {i : Int} (h : 64 ≤ i % 256) :
    bzhi x (word i) = x := by
  have := index_word i
  unfold bzhi; rw [ite_eq_right (by omega)]

/-- The index 0 clears everything. -/
theorem bzhi_zero {w : Nat} (hw : 0 < w) (x : BitVec w) {i : Int} (h : i % 256 = 0) :
    bzhi x (word i) = 0 := by
  have := index_word i
  have e : (word i).toNat % 256 = 0 := by omega
  unfold bzhi; rw [e, ite_eq_left hw]; simp

theorem bzhi_word_zero (x : Word) {i : Int} (h : i % 256 = 0) : bzhi x (word i) = word 0 :=
  bzhi_zero (by norm_num) x h

/-- The index 1 keeps the lowest bit. -/
theorem bzhi_word_one (a : Int) {i : Int} (h : i % 256 = 1) : bzhi (word a) (word i) = word (a % 2) := by
  have := index_word i
  have e : (word i).toNat % 256 = 1 := by omega
  unfold bzhi; rw [e, ite_eq_left (by norm_num)]; exact word_and_one a

theorem carryCmp_ones (x : Word) : carryCmp (word (-1)) x = false := by
  have := x.isLt
  simp only [carryCmp, BitVec.ult, show (word (-1)).toNat = 2 ^ 64 - 1 from rfl, decide_eq_false_iff_not]
  omega

theorem carryCmp_zero (a : Int) : carryCmp (word 0) (word a) = decide (a % 2 ^ 64 ≠ 0) := by
  have := word_toNat a
  simp only [carryCmp, BitVec.ult, show (word 0).toNat = 0 from rfl]
  congr 1; apply propext; omega

theorem signTest8_zero (x : Word) : signTest8 (word 0) x = false := by
  simp [signTest8, word_zero]

theorem signTest8_ones (a : Int) : signTest8 (word (-1)) (word a) = decide (128 ≤ a % 256) := by
  have := word_toNat a
  rw [signTest8, word_ones_and, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  congr 1; apply propext; omega

end NistP.Inversion
