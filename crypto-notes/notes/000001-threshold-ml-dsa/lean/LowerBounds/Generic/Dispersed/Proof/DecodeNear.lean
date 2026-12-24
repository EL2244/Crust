import LowerBounds.Generic.Dispersed.Statement
import LowerBounds.Generic.Dispersed.Proof.WindowsUnit
/-! # Rounding, sums of bits, and one digit of a window -/
namespace LowerBounds.Generic.Dispersed
open Finset

theorem near_spec (a : ℕ) {b : ℕ} (hb : 0 < b) : 2 * |(a : ℤ) - b * near a b| ≤ b := by
  have h1 := Nat.div_add_mod (2 * a + b) (2 * b)
  have h2 := Nat.mod_lt (2 * a + b) (show 0 < 2 * b by omega)
  unfold near
  generalize (2 * a + b) / (2 * b) = n at *
  generalize (2 * a + b) % (2 * b) = r at *
  have h3 : (2 * b * n + r : ℤ) = 2 * a + b := by exact_mod_cast h1
  have h4 : (r : ℤ) < 2 * b := by exact_mod_cast h2
  have h5 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have : 2 * ((a : ℤ) - b * n) = r - b := by linarith
  rcases abs_cases ((a : ℤ) - b * n) with h | h <;> linarith [h.1]

theorem near_eq {a b : ℕ} {n : ℤ} (h : 2 * |(a : ℤ) - b * n| < b) : (near a b : ℤ) = n := by
  have hb : 0 < b := by have := abs_nonneg ((a : ℤ) - b * n); omega
  have h1 := near_spec a hb
  generalize (near a b : ℤ) = m at *
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h2 := abs_le.1 (show |(a : ℤ) - b * m| ≤ |(a : ℤ) - b * m| from le_rfl)
  have h3 := abs_le.1 (show |(a : ℤ) - b * n| ≤ |(a : ℤ) - b * n| from le_rfl)
  rcases lt_trichotomy m n with e | e | e
  · nlinarith [mul_le_mul_of_nonneg_left (show m + 1 ≤ n by omega) hb'.le]
  · exact e
  · nlinarith [mul_le_mul_of_nonneg_left (show n + 1 ≤ m by omega) hb'.le]

/-- A value rounded to `b` bits and lifted back moves by a small integer, modulo `P`. -/
theorem lift_send {P : ℕ} [NeZero P] (b : ℕ) (v : ZMod P) : ∃ η : ℤ, 2 * 2 ^ b * |η| ≤ P + 2 ^ b ∧
    ((near (P * (near (2 ^ b * v.val) P % 2 ^ b)) (2 ^ b) : ℕ) : ZMod P) = v + η := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have h1 := near_spec (2 ^ b * v.val) hP
  set y' := near (2 ^ b * v.val) P
  have h2 := near_spec (P * (y' % 2 ^ b)) (Nat.two_pow_pos b)
  set L := near (P * (y' % 2 ^ b)) (2 ^ b)
  have h3 : ((2 : ℤ) ^ b * (y' / 2 ^ b : ℕ) + (y' % 2 ^ b : ℕ)) = y' := by exact_mod_cast Nat.div_add_mod y' (2 ^ b)
  refine ⟨L + P * (y' / 2 ^ b : ℕ) - v.val, ?_, by push_cast; simp⟩
  push_cast at h1 h2 h3 ⊢
  have e : (2 : ℤ) ^ b * (L + P * (y' / 2 ^ b) - v.val) =
      -((2 : ℤ) ^ b * v.val - P * y') - (P * (y' % 2 ^ b) - 2 ^ b * L) := by linear_combination (P : ℤ) * h3
  have : (2 : ℤ) ^ b * |(L : ℤ) + P * (y' / 2 ^ b) - v.val| ≤
      |(2 : ℤ) ^ b * v.val - P * y'| + |(P : ℤ) * (y' % 2 ^ b) - 2 ^ b * L| := by
    rw [← abs_of_pos (show (0 : ℤ) < 2 ^ b by positivity), ← abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ b by positivity), e]
    exact (abs_sub _ _).trans (by rw [abs_neg])
  linarith

/-- If `p z` lies within `P/2` of `P m`, the digit of `z` is `m` modulo `p`. -/
theorem digit_eq {P : ℕ} [NeZero P] (p : ℕ) (z m : ℤ) (h : 2 * |p * z - P * m| < P) :
    ((near (p * (z : ZMod P).val) P : ℕ) : ZMod p) = m := by
  obtain ⟨k, hk⟩ : (P : ℤ) ∣ ((z : ZMod P).val : ℤ) - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; simp)
  have := near_eq (a := p * (z : ZMod P).val) (b := P) (n := m + p * k) (by
    rw [show ((p * (z : ZMod P).val : ℕ) : ℤ) - P * (m + p * k) = p * z - P * m by push_cast; linear_combination (p : ℤ) * hk]
    exact h)
  rw [← Int.cast_natCast, this]; push_cast; simp

theorem bits_lt (c : ℕ → Bool) (n : ℕ) : ∑ t ∈ range n, (if c t then 2 ^ t else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; split_ifs <;> omega
theorem bits_testBit (c : ℕ → Bool) (n s : ℕ) (hs : s < n) : (∑ t ∈ range n, if c t then 2 ^ t else 0).testBit s = c s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    have hlt := Nat.testBit_lt_two_pow (bits_lt c n)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
    · split_ifs
      · rw [add_comm, Nat.testBit_two_pow_add_gt h, ih h]
      · rw [add_zero, ih h]
    · split_ifs with h
      · rw [add_comm, Nat.testBit_two_pow_add_eq, hlt, h]; rfl
      · rw [add_zero, hlt]; simpa using h
theorem byte_bits (c : Fin 256) : Fin.ofNat 256 (∑ s ∈ range 8, if c.val.testBit s then 2 ^ s else 0) = c := by
  revert c; decide +kernel

/-- The three bounds of Lemma 2 leave the errors under half a step. -/
theorem errors_small {P p W B two A1 A2 A3 : ℤ} (hP : 0 < P) (hW : 0 ≤ p * W) (htwo : 0 < two) (hB : 1024 ≤ B)
    (h1 : 17 * p * W ≤ 16 * two) (h2 : 36 * p * W * B ≤ P)
    (a1 : 1024 * A1 ≤ p * W * B) (a2 : A2 ≤ p * W * B) (a3 : 2 * two * A3 ≤ p * W * (P + two)) :
    2 * (A1 + A2 + A3) < P := by
  have h3 : 17 * (2 * A3) ≤ 16 * P + 17 * (p * W) := by
    refine le_of_mul_le_mul_left ?_ htwo
    nlinarith [mul_le_mul_of_nonneg_left h1 hP.le]
  have h4 : 1024 * (p * W) ≤ p * W * B := by nlinarith
  nlinarith

end LowerBounds.Generic.Dispersed
