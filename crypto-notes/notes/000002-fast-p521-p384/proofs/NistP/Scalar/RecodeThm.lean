import Mathlib.Tactic.LinearCombination
import NistP.Scalar.WindowGroup

/-!
# The recodings are right
-/
namespace NistP

theorem or_one_eq (x : ℕ) : x ||| 1 = 2 * (x / 2) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have : (2 * (x / 2) + 1) / 2 = x / 2 := by omega
    simp [this]

theorem oddPrefix_eq (K p : ℕ) : oddPrefix K p = 2 * (K / 2 ^ (p + 1)) + 1 := by
  rw [oddPrefix, or_one_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]

theorem oddPrefix_odd (K p : ℕ) : oddPrefix K p % 2 = 1 := by rw [oddPrefix_eq]; omega

theorem oddPrefix_pos (K p : ℕ) : 0 < oddPrefix K p := by rw [oddPrefix_eq]; omega

theorem oddPrefix_zero {K : ℕ} (hK : K % 2 = 1) : oddPrefix K 0 = K := by
  rw [oddPrefix_eq]; simp; omega

theorem oddPrefix_le (K p : ℕ) : oddPrefix K p ≤ K >>> p + 1 := by
  rw [oddPrefix, or_one_eq]; omega

theorem oddPrefix_le_of_le {K B : ℕ} (h : K ≤ B) (p : ℕ) : oddPrefix K p ≤ B >>> p + 1 := by
  refine (oddPrefix_le K p).trans ?_
  simp only [Nat.shiftRight_eq_div_pow]
  exact Nat.succ_le_succ (Nat.div_le_div_right h)

/-- The top digit fits the table. -/
theorem oddPrefix_lt {K p w : ℕ} (hw : 1 ≤ w) (hK : K < 2 ^ (p + w)) : oddPrefix K p < 2 ^ w := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [oddPrefix_eq]
  have : K / 2 ^ (p + 1) < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    convert hK using 2; omega
  rw [pow_succ 2 w]; omega

/-- The digit is `2 m + 1 - 2 ^ w` for `m` the `w` bits above bit `p`. -/
theorem oddDigit_eq (K p w : ℕ) :
    oddDigit K p w = 2 * (bitsAt K (p + 1) w : ℤ) + 1 - 2 ^ w := by
  rw [oddDigit, oddPrefix_eq, bitsAt, Nat.shiftRight_eq_div_pow]
  generalize K / 2 ^ (p + 1) = q
  have : (2 * q + 1) % 2 ^ (w + 1) = 2 * (q % 2 ^ w) + 1 := by
    have h := Nat.mod_lt q (show 2 ^ w > 0 by positivity)
    have h2 := Nat.div_add_mod q (2 ^ w)
    have : 2 * q + 1 = 2 * (q % 2 ^ w) + 1 + 2 ^ (w + 1) * (q / 2 ^ w) := by
      rw [pow_succ]; nlinarith
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  rw [this]; push_cast; ring

theorem bitsAt_lt (K p w : ℕ) : bitsAt K p w < 2 ^ w := Nat.mod_lt _ (by positivity)

/-- STATUS: A digit of width `w ≥ 1` is odd. -/
theorem oddDigit_odd (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) : oddDigit K p w % 2 = 1 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [oddDigit_eq, pow_succ]; omega

/-- STATUS: A digit of width `w` is below `2 ^ w` in size. -/
theorem oddDigit_abs_lt (K p w : ℕ) : |oddDigit K p w| < 2 ^ w := by
  have h : (bitsAt K (p + 1) w : ℤ) < 2 ^ w := by exact_mod_cast bitsAt_lt K (p + 1) w
  rw [oddDigit_eq, abs_lt]; constructor <;> omega

theorem oddDigit_ne_zero (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) : oddDigit K p w ≠ 0 := by
  have := oddDigit_odd K p hw; omega

theorem div_pow_split (K p w : ℕ) :
    K / 2 ^ p = 2 ^ w * (K / 2 ^ (p + w)) + bitsAt K p w := by
  rw [bitsAt, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

/-- STATUS: One window: the digits from bit `p` on are `2 ^ w` times those from bit `p + w` on, plus the
digit at bit `p`.  No carry passes between digits. -/
theorem oddPrefix_step (K p w : ℕ) :
    (oddPrefix K p : ℤ) = 2 ^ w * oddPrefix K (p + w) + oddDigit K p w := by
  rw [oddDigit_eq, oddPrefix_eq, oddPrefix_eq, div_pow_split K (p + 1) w,
    show p + 1 + w = p + w + 1 by omega]
  push_cast; ring

/-- STATUS: Merged digits: a digit of width `w₁ + w₂` is `2 ^ w₁` times the digit of width `w₂` above
plus the digit of width `w₁` below. -/
theorem oddDigit_merge (K p w₁ w₂ : ℕ) :
    oddDigit K p (w₁ + w₂) = 2 ^ w₁ * oddDigit K (p + w₁) w₂ + oddDigit K p w₁ := by
  have h1 := oddPrefix_step K p (w₁ + w₂)
  have h2 := oddPrefix_step K p w₁
  have h3 := oddPrefix_step K (p + w₁) w₂
  rw [← add_assoc, pow_add] at h1
  rw [h3] at h2
  linear_combination h2 - h1

/-- STATUS: The top digit is a digit like the others once bit `p + w` is set: for `K < 2 ^ (p + w)`
it is the digit at `p` of `K + 2 ^ (p + w)`. -/
theorem oddDigit_top {K p w : ℕ} (hK : K < 2 ^ (p + w)) (hw : 1 ≤ w) :
    oddDigit (K + 2 ^ (p + w)) p w = oddPrefix K p := by
  have h := oddPrefix_step (K + 2 ^ (p + w)) p w
  have h1 : oddPrefix (K + 2 ^ (p + w)) (p + w) = 1 := by
    rw [oddPrefix_eq, Nat.div_eq_of_lt (by rw [pow_succ]; omega)]
  have h2 : oddPrefix (K + 2 ^ (p + w)) p = oddPrefix K p + 2 ^ w := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hw
    rw [oddPrefix_eq, oddPrefix_eq, show p + (w + 1) = (p + 1) + w by omega, pow_add,
      Nat.add_mul_div_left _ _ (by positivity), pow_succ]
    ring
  rw [h1, h2] at h
  push_cast at h
  linarith

/-- Setting bit `t` does not change the digits below the top one. -/
theorem oddDigit_add_pow {K p w t : ℕ} (h : p + w < t) :
    oddDigit (K + 2 ^ t) p w = oddDigit K p w := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [oddDigit_eq, oddDigit_eq, bitsAt, bitsAt, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show p + w + c + 1 = (p + 1) + (w + c) by omega, pow_add,
    Nat.add_mul_div_left _ _ (by positivity), pow_add 2 w c, Nat.add_mul_mod_self_left]

/-- Digits do not look at bit 0: `K` and `K ||| 1` have the same. -/
theorem oddPrefix_or_one (K p : ℕ) : oddPrefix (K ||| 1) p = oddPrefix K p := by
  rw [oddPrefix_eq, oddPrefix_eq, or_one_eq, pow_succ', ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  congr 3; omega

theorem oddDigit_or_one (K p w : ℕ) : oddDigit (K ||| 1) p w = oddDigit K p w := by
  rw [oddDigit, oddDigit, oddPrefix_or_one]

theorem hornerVal_append (w : ℕ) (top d : ℤ) (ds : List ℤ) :
    hornerVal w top (ds ++ [d]) = hornerVal w (d + 2 ^ w * top) ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih => simp [hornerVal, ih]

/-- STATUS: For odd `K`, the `m` digits of width `w` and the top digit sum to `K`. -/
theorem hornerVal_oddDigits {K : ℕ} (hK : K % 2 = 1) (w m : ℕ) :
    hornerVal w (oddPrefix K (w * m)) (oddDigits K w m) = K := by
  induction m with
  | zero => simp [oddDigits, hornerVal, oddPrefix_zero hK]
  | succ m ih =>
    rw [oddDigits, List.range_succ, List.map_append, List.map_singleton, hornerVal_append,
      ← ih, oddDigits, oddPrefix_step K (w * m) w, Nat.mul_succ, add_comm]

/-- STATUS: The digit is the entry `2 * index + 1` of the table of odd multiples, with the sign given by
one bit; the index is `w - 1` bits, inverted if the digit is negative. -/
theorem oddDigit_index (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    oddDigit K p w = sgn (oddNeg K p w) * (2 * (oddIndex K p w : ℤ) + 1) ∧
      oddIndex K p w < 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  simp only [Nat.add_sub_cancel]
  have hb := bitsAt_lt K (p + 1) v
  have hsplit : bitsAt K (p + 1) (v + 1)
      = bitsAt K (p + 1) v + 2 ^ v * (if K.testBit (p + (v + 1)) then 1 else 0) := by
    rw [bitsAt, bitsAt, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show p + 1 + v = p + (v + 1) by omega]
    have := Nat.mod_two_eq_zero_or_one (K / 2 ^ (p + (v + 1)))
    rcases this with h | h <;> simp [h]
  have hx : bitsAt K (p + 1) v ^^^ (2 ^ v - 1) = 2 ^ v - 1 - bitsAt K (p + 1) v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.sub_sub, Nat.add_comm 1,
      Nat.testBit_two_pow_sub_succ hb]
    by_cases hi : i < v
    · simp [hi]
    · have : (bitsAt K (p + 1) v).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, this]
  rw [oddDigit_eq, hsplit, oddIndex, oddNeg]
  simp only [Nat.add_sub_cancel]
  cases hbit : K.testBit (p + (v + 1))
  · simp only [sgn, Bool.not_false, ite_true, hx]
    have h1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    refine ⟨?_, by omega⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub h1]
    push_cast; simp; ring
  · simp only [sgn, Bool.not_true]
    refine ⟨?_, by simpa using hb⟩
    simp; ring

example : oddDigits 1234567 5 4 = [-25, 21, 21, 5] ∧ oddPrefix 1234567 20 = 1 := by decide

/-! ## Choosing the odd representative -/

section
variable {n k : ℕ}

theorem sgn_not (s : Bool) : sgn (!s) = -sgn s := by cases s <;> simp [sgn]

theorem sgn_xor (s t : Bool) : sgn (s ^^ t) = sgn s * sgn t := by
  cases s <;> cases t <;> simp [sgn]

theorem sgn_mul_self (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]

/-- STATUS: For odd `n` and `k < n`, `makeOdd` gives an odd `K` in `[1, n]` with `±K ≡ k`; `K = n` only
for `k = 0`. -/
theorem makeOdd_spec (hn : n % 2 = 1) (hk : k < n) :
    (makeOdd n k).1 % 2 = 1 ∧ (makeOdd n k).1 ≤ n ∧ ((makeOdd n k).1 = n ↔ k = 0) ∧
      (n : ℤ) ∣ sgn (makeOdd n k).2 * (makeOdd n k).1 - k := by
  unfold makeOdd
  split
  · exact ⟨‹_›, hk.le, by simp; omega, by simp [sgn]⟩
  · refine ⟨by simp; omega, by simp, by simp; omega, ⟨-1, ?_⟩⟩
    simp only [sgn, ite_true]; rw [Nat.cast_sub hk.le]; ring

/-- STATUS: For odd `n` and `k < n`, `makeOddHigh` gives an odd `K` in `[n, 2 n)` with `±K ≡ k`; `K = n`
only for `k = 0`. -/
theorem makeOddHigh_spec (hn : n % 2 = 1) (hk : k < n) :
    (makeOddHigh n k).1 % 2 = 1 ∧ n ≤ (makeOddHigh n k).1 ∧ (makeOddHigh n k).1 < 2 * n ∧
      ((makeOddHigh n k).1 = n ↔ k = 0) ∧
      (n : ℤ) ∣ sgn (makeOddHigh n k).2 * (makeOddHigh n k).1 - k := by
  unfold makeOddHigh
  split
  · refine ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, ⟨-2, ?_⟩⟩
    simp only [sgn, ite_true]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  · exact ⟨by simp; omega, by simp, by simp; omega, by simp, ⟨1, by simp [sgn]⟩⟩

/-- STATUS: For `n < 2 ^ (t + 1)` and `k < n`, `makeShort` gives `K < 2 ^ t` with `±K ≡ k`; `K = 0` only
for `k = 0`. -/
theorem makeShort_spec {t : ℕ} (hn : n < 2 ^ (t + 1)) (hk : k < n) :
    (makeShort t n k).1 < 2 ^ t ∧ ((makeShort t n k).1 = 0 ↔ k = 0) ∧
      (n : ℤ) ∣ sgn (makeShort t n k).2 * (makeShort t n k).1 - k := by
  have : 0 < 2 ^ t := by positivity
  rw [pow_succ] at hn
  unfold makeShort
  split
  · exact ⟨‹_›, by simp, by simp [sgn]⟩
  · refine ⟨by simp; omega, by simp; omega, ⟨-1, ?_⟩⟩
    simp only [sgn, ite_true]; rw [Nat.cast_sub hk.le]; ring

/-- STATUS: For `bad < n` and odd `x`, `avoid` keeps the signed value modulo `n`, gives an odd number
other than `bad`, gives `n` only from `n`, and is at most `max (x, 2 n - bad)`. -/
theorem avoid_spec {bad : ℕ} (hb : bad < n) (x : ℕ × Bool) (hx : x.1 % 2 = 1) :
    (avoid n bad x).1 % 2 = 1 ∧ (avoid n bad x).1 ≠ bad ∧ ((avoid n bad x).1 = n ↔ x.1 = n) ∧
      (avoid n bad x).1 ≤ max x.1 (2 * n - bad) ∧
      (n : ℤ) ∣ sgn (avoid n bad x).2 * (avoid n bad x).1 - sgn x.2 * x.1 := by
  unfold avoid
  split
  · rename_i h
    refine ⟨by simp; omega, by simp; omega, by simp; omega, by simp, ⟨-2 * sgn x.2, ?_⟩⟩
    simp only [sgn_not]; rw [Nat.cast_sub (by omega), h]; push_cast; ring
  · exact ⟨hx, ‹_›, Iff.rfl, le_max_left _ _, by simp⟩

end

/-- Congruent multipliers give the same point. -/
theorem zsmul_congr {G : Type*} [AddCommGroup G] {P : G} {n : ℕ} (hP : addOrderOf P = n) {a b : ℤ}
    (h : (n : ℤ) ∣ a - b) : a • P = b • P := by
  rw [← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hP]; exact h

end NistP
