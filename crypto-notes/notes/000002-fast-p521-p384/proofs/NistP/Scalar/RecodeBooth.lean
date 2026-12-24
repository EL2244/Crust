import NistP.Scalar.RecodeThm

/-!
# Booth digits
-/
namespace NistP

theorem bitBelow_le (K p : ℕ) : bitBelow K p ≤ 1 := by unfold bitBelow; omega

theorem bitBelow_zero (K : ℕ) : bitBelow K 0 = 0 := by simp [bitBelow]

theorem bitBelow_succ (K p : ℕ) : bitBelow K (p + 1) = K / 2 ^ p % 2 := by
  rw [bitBelow, Nat.shiftRight_eq_div_pow, pow_succ', Nat.mul_div_mul_left _ _ (by omega)]

theorem boothPrefix_zero (K : ℕ) : boothPrefix K 0 = K := by simp [boothPrefix, bitBelow_zero]

theorem boothPrefix_le (K p : ℕ) : boothPrefix K p ≤ K >>> p + 1 :=
  Nat.add_le_add_left (bitBelow_le K p) _

/-- Above the scalar's bits, with one bit to spare, the prefix is zero. -/
theorem boothPrefix_eq_zero {K p : ℕ} (h : K < 2 ^ p) : boothPrefix K (p + 1) = 0 := by
  rw [boothPrefix, bitBelow_succ, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h,
    Nat.div_eq_of_lt (by rw [pow_succ]; omega)]

/-- The top digit fits a table of the multiples up to `2 ^ v`. -/
theorem boothPrefix_le_pow {K p v : ℕ} (h : K < 2 ^ (p + v)) : boothPrefix K p ≤ 2 ^ v := by
  have := boothPrefix_le K p
  have h2 : K / 2 ^ p < 2 ^ v := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact h
  rw [Nat.shiftRight_eq_div_pow] at this; omega

/-- STATUS: One window of Booth digits: the prefix at bit `p` is `2 ^ w` times the prefix at bit `p + w`
plus the digit. -/
theorem boothPrefix_step (K p w : ℕ) :
    (boothPrefix K p : ℤ) = 2 ^ w * boothPrefix K (p + w) + boothDigit K p w := by
  rw [boothPrefix, boothPrefix, boothDigit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    div_pow_split K p w]
  push_cast; ring

theorem boothDigit_eq (K p v : ℕ) :
    boothDigit K p (v + 1)
      = (bitsAt K p v : ℤ) + bitBelow K p - 2 ^ v * bitBelow K (p + (v + 1)) := by
  have : bitsAt K p (v + 1) = bitsAt K p v + 2 ^ v * bitBelow K (p + (v + 1)) := by
    rw [bitsAt, bitsAt, Nat.mod_pow_succ, ← add_assoc, bitBelow_succ, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add]
  rw [boothDigit, this]; push_cast; ring

/-- STATUS: A Booth digit of width `w ≥ 1` is at most `2 ^ (w - 1)` in size. -/
theorem boothDigit_abs_le (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) : |boothDigit K p w| ≤ 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h : (bitsAt K p v : ℤ) < 2 ^ v := by exact_mod_cast bitsAt_lt K p v
  have h1 := bitBelow_le K p
  have h2 := bitBelow_le K (p + (v + 1))
  rw [boothDigit_eq, Nat.add_sub_cancel, abs_le]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with e | e <;> rw [e] <;> constructor <;> omega

/-- The lowest digit is below `2 ^ (w - 1)`. -/
theorem boothDigit_zero_lt (K : ℕ) {w : ℕ} (hw : 1 ≤ w) : boothDigit K 0 w < 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h : (bitsAt K 0 v : ℤ) < 2 ^ v := by exact_mod_cast bitsAt_lt K 0 v
  rw [boothDigit_eq, Nat.add_sub_cancel, bitBelow_zero]
  have : (0 : ℤ) ≤ 2 ^ v * bitBelow K (0 + (v + 1)) := by positivity
  omega

/-- The `m` Booth digits of width `w`, lowest first. -/
def boothDigits (K w m : ℕ) : List ℤ := (List.range m).map fun i => boothDigit K (w * i) w

/-- STATUS: The Booth digits and the top prefix sum to `K`. -/
theorem hornerVal_boothDigits (K w m : ℕ) :
    hornerVal w (boothPrefix K (w * m)) (boothDigits K w m) = K := by
  induction m with
  | zero => simp [boothDigits, hornerVal, boothPrefix_zero]
  | succ m ih =>
    rw [boothDigits, List.range_succ, List.map_append, List.map_singleton, hornerVal_append,
      ← ih, boothDigits, boothPrefix_step K (w * m) w, Nat.mul_succ, add_comm]

example : boothDigits 1234567 5 5 = [7, -12, -10, 6, 1] := by decide

/-- STATUS: From the `w + 1` bits `p - 1 .. p + w - 1` of `K`, `boothSplit` gives size and sign of the
Booth digit. -/
theorem boothSplit_spec (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    boothDigit K p w = sgn (boothSplit w (bitsAt (2 * K) p (w + 1))).2 *
      (boothSplit w (bitsAt (2 * K) p (w + 1))).1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hb := bitsAt_lt K p v
  have h1 := bitBelow_le K p
  have h2 := bitBelow_le K (p + (v + 1))
  have hq : 2 * K / 2 ^ p / 2 = K / 2 ^ p := by
    rw [Nat.div_div_eq_div_mul, mul_comm (2 ^ p) 2, Nat.mul_div_mul_left _ _ (by omega)]
  have hx : bitsAt (2 * K) p (v + 1 + 1)
      = bitBelow K p + 2 * bitsAt K p v + 2 ^ (v + 1) * bitBelow K (p + (v + 1)) := by
    rw [bitsAt, Nat.mod_pow_succ, bitBelow, bitBelow, bitsAt]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul, ← pow_add, pow_succ' 2 v, Nat.mod_mul, hq]
  have hlow : bitBelow K p + 2 * bitsAt K p v < 2 ^ (v + 1) := by rw [pow_succ]; omega
  rw [boothDigit_eq, boothSplit, hx]
  generalize bitBelow K p = b at *
  generalize bitsAt K p v = m at *
  simp only [Nat.shiftRight_eq_div_pow, pow_one]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with e | e <;> rw [e]
  · have : (b + 2 * m + 2 ^ (v + 1) * 0).testBit (v + 1) = false :=
      Nat.testBit_lt_two_pow (by simpa using hlow)
    simp only [this, sgn]
    simp; omega
  · have : (b + 2 * m + 2 ^ (v + 1) * 1).testBit (v + 1) = true := by
      rw [mul_one, add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlow]; rfl
    simp only [this, sgn, ite_true]
    have e2 : (2 : ℤ) ^ v = ((2 ^ v : ℕ) : ℤ) := by push_cast; rfl
    rw [e2, pow_succ, pow_succ]
    generalize 2 ^ v = t at *
    omega

end NistP
