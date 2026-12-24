import NistP.Scalar.RecodeWords
import Mathlib.Tactic.IntervalCases
import NistP.Scalar.RecodeThm
import NistP.Scalar.TableLookup

/-!
# Recoding on 64-bit words is right
-/
namespace NistP

theorem testBit_wordsVal (k : List (BitVec 64)) (j : ℕ) :
    (wordsVal k).testBit j = (k.getD (j / 64) 0).getLsbD (j % 64) := by
  induction k generalizing j with
  | nil => simp [wordsVal]
  | cons x xs ih =>
    rw [wordsVal, Nat.add_comm, Nat.testBit_two_pow_mul_add _ x.isLt]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [ih, show j / 64 = (j - 64) / 64 + 1 by omega, show j % 64 = (j - 64) % 64 by omega]; rfl

theorem wordsVal_lt (k : List (BitVec 64)) : wordsVal k < 2 ^ (64 * k.length) := by
  induction k with
  | nil => simp [wordsVal]
  | cons x xs ih =>
    have := x.isLt
    rw [wordsVal, List.length_cons, Nat.mul_succ, pow_add]; omega

/-- STATUS: The bits that code takes from two neighbouring words are the `w` bits of the number from bit
`p` on. -/
theorem wordBits_toNat (k : List (BitVec 64)) (p : ℕ) {w : ℕ} (hw : w ≤ 64) :
    (wordBits k p w).toNat = bitsAt (wordsVal k) p w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitsAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_wordsVal, BitVec.testBit_toNat,
    wordBits, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < w
  · have h64 : i < 64 := by omega
    by_cases h : p % 64 + i < 64
    · rw [show (p + i) / 64 = p / 64 by omega, show (p + i) % 64 = p % 64 + i by omega]
      simp [hi, h64, show i < 64 - p % 64 by omega]
    · rw [show (p + i) / 64 = p / 64 + 1 by omega, show (p + i) % 64 = i - (64 - p % 64) by omega,
        BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ p % 64 + i)]
      simp [hi, h64, show ¬ i < 64 - p % 64 by omega]
  · simp [hi]

/-- STATUS: One word suffices where the bits do not cross a word boundary. -/
theorem wordBitsLow_toNat (k : List (BitVec 64)) {p w : ℕ} (hw : p % 64 + w ≤ 64) :
    (wordBitsLow k p w).toNat = bitsAt (wordsVal k) p w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitsAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_wordsVal, BitVec.testBit_toNat,
    wordBitsLow, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : i < w
  · rw [show (p + i) / 64 = p / 64 by omega, show (p + i) % 64 = p % 64 + i by omega]
    simp [hi, show i < 64 by omega]
  · simp [hi]

theorem half_word (x y : BitVec 64) :
    ((x >>> 1) ||| (y <<< 63)).toNat = x.toNat / 2 + 2 ^ 63 * (y.toNat % 2) := by
  have := x.isLt
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show y.toNat * 2 ^ 63 % 2 ^ 64 = 2 ^ 63 * (y.toNat % 2) by omega, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

/-- STATUS: Shifting the words right by one bit halves the number and takes bit 0 of `top` in as the
highest bit. -/
theorem wordsHalf_val (top : BitVec 64) (k : List (BitVec 64)) :
    wordsVal (wordsHalf top k) = (wordsVal k + 2 ^ (64 * k.length) * (top.toNat % 2)) / 2 := by
  induction k with
  | nil => simp [wordsVal, wordsHalf]
  | cons x xs ih =>
    rw [wordsHalf, wordsVal, wordsVal, ih, half_word, List.length_cons, Nat.mul_succ, pow_add]
    have : (xs.headD top).toNat % 2 = (wordsVal xs + 2 ^ (64 * xs.length) * (top.toNat % 2)) % 2 := by
      cases xs with
      | nil => simp [wordsVal]
      | cons y ys =>
        rw [List.length_cons, Nat.mul_succ, pow_add, wordsVal, mul_comm _ (2 ^ 64), mul_assoc]
        simp only [List.headD_cons]; omega
    rw [this, mul_comm _ (2 ^ 64), mul_assoc]
    generalize 2 ^ (64 * xs.length) * (top.toNat % 2) = T
    omega

/-- STATUS: With a one shifted in at the top, halving `m` words gives the string of signs
`signBits (64 m) K`. -/
theorem wordsHalf_signBits (k : List (BitVec 64)) :
    wordsVal (wordsHalf 1 k) = signBits (64 * k.length) (wordsVal k) := by
  rw [wordsHalf_val, signBits, Nat.shiftRight_eq_div_pow]; simp

/-- STATUS: For `K < 2 ^ t` the string of signs is `K >>> 1` with bit `t - 1` set. -/
theorem signBits_eq_or {t K : ℕ} (ht : 1 ≤ t) (hK : K < 2 ^ t) :
    signBits t K = K >>> 1 ||| 2 ^ (t - 1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have e : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  have := Nat.two_pow_add_eq_or_of_lt (i := u) (b := K / 2) (by omega) 1
  rw [signBits, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_sub_cancel, pow_one,
    Nat.or_comm]
  rw [mul_one] at this
  omega

/-- STATUS: Adding to the lowest word alone adds to the number, where it does not overflow (as from
`n - c` to `n + c`). -/
theorem wordsVal_add_low (x c : BitVec 64) (xs : List (BitVec 64)) (h : x.toNat + c.toNat < 2 ^ 64) :
    wordsVal ((x + c) :: xs) = wordsVal (x :: xs) + c.toNat := by
  rw [wordsVal, wordsVal, BitVec.toNat_add, Nat.mod_eq_of_lt h]; omega

theorem getD_wordsShl (s : ℕ) : ∀ (k : List (BitVec 64)) (b : BitVec 64) (i : ℕ),
    (wordsShl s b k).getD i 0 =
      if i < k.length then (k.getD i 0 <<< s) ||| ((b :: k).getD i 0 >>> (64 - s)) else 0
  | [], _, _ => by simp [wordsShl]
  | x :: xs, b, 0 => by simp [wordsShl]
  | x :: xs, b, i + 1 => by
    have := getD_wordsShl s xs x i
    simpa [wordsShl] using this

theorem length_wordsShl (s : ℕ) : ∀ (k : List (BitVec 64)) (b : BitVec 64),
    (wordsShl s b k).length = k.length
  | [], _ => rfl
  | x :: xs, _ => by simp [wordsShl, length_wordsShl s xs x]

/-- STATUS: Shifting the words left by `s ≤ 64` bits, with zeros coming in, multiplies by `2 ^ s` and
drops what leaves the top word. -/
theorem wordsShl_val {s : ℕ} (hs : s ≤ 64) (k : List (BitVec 64)) :
    wordsVal (wordsShl s 0 k) = (wordsVal k <<< s) % 2 ^ (64 * k.length) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_wordsVal, getD_wordsShl, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    testBit_wordsVal]
  by_cases hj : j < 64 * k.length
  · rw [ite_eq_left (by omega), BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have h64 : j % 64 < 64 := Nat.mod_lt _ (by omega)
    by_cases h : s ≤ j % 64
    · rw [show (j - s) / 64 = j / 64 by omega, show (j - s) % 64 = j % 64 - s by omega,
        BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 64 - s + j % 64)]
      simp [hj, h64, show ¬ j % 64 < s by omega, show j ≥ s by omega]
    · by_cases h' : s ≤ j
      · rw [show j / 64 = (j - s) / 64 + 1 by omega, show (j - s) % 64 = 64 - s + j % 64 by omega]
        simp [hj, show j % 64 < s by omega, h']
      · rw [show j / 64 = 0 by omega]
        simp [show j % 64 < s by omega, h']
  · rw [ite_eq_right (by omega)]; simp [hj]

/-- STATUS: Reading digits from the top: after a shift left by `s` within `T` bits, the highest `w` bits
are the `w` bits of the number from bit `T - w - s` on. -/
theorem bitsAt_shiftLeft (H : ℕ) {T s w : ℕ} (h : s + w ≤ T) :
    bitsAt ((H <<< s) % 2 ^ T) (T - w) w = bitsAt H (T - w - s) w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bitsAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hi : i < w
  · rw [show T - w + i - s = T - w - s + i by omega]
    simp [hi, show T - w + i < T by omega, show T - w + i ≥ s by omega]
  · simp [hi]

/-- Shifts in a row add up. -/
theorem shiftLeft_mod_shiftLeft (H T s s' : ℕ) :
    (((H <<< s) % 2 ^ T) <<< s') % 2 ^ T = (H <<< (s + s')) % 2 ^ T := by
  simp only [Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, pow_add, mul_assoc]

/-- STATUS: The digit read from the top of a word has the index and sign of `oddWord` on its highest `w`
bits. -/
theorem topDigit_eq {w : ℕ} (h1 : 1 ≤ w) (h2 : w ≤ 64) (top : BitVec 64) :
    topDigit w top = oddWord w (top >>> (64 - w)) := by
  have e : top >>> (64 - w) >>> (w - 1) = top >>> 63 := by
    rw [← BitVec.shiftRight_add]; congr 1; omega
  have hneg : ~~~(top.sshiftRight 63) = -((top >>> 63) ^^^ 1#64) := by
    rw [sshift63, ushift63]; cases top.msb <;> decide
  simp only [topDigit, oddWord, e, ← hneg]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : ((1#64 <<< (w - 1)) - 1#64) = BitVec.ofNat 64 (2 ^ (w - 1) - 1) := by
    interval_cases w <;> decide
  rw [hm, sshift63]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    getLsbD_maskOf, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < w - 1
  · simp [hi, show 64 - w + i < 64 by omega]
  · simp [h]

/-- STATUS: The index need not be masked if only its lowest `w - 1` bits are read:
`(top ^ neg) >> (64 - w)` agrees with the index of `topDigit` modulo `2 ^ (w - 1)`. -/
theorem topDigit_unmasked {w : ℕ} (h1 : 1 ≤ w) (h2 : w ≤ 64) (top : BitVec 64) :
    ((top ^^^ (topDigit w top).2) >>> (64 - w)).toNat % 2 ^ (w - 1) = (topDigit w top).1.toNat := by
  have hm : ((1#64 <<< (w - 1)) - 1#64).toNat = 2 ^ (w - 1) - 1 := by
    interval_cases w <;> decide
  simp only [topDigit]
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem wordsSub_spec : ∀ (x y : List (BitVec 64)) (b : Bool), x.length = y.length →
    (wordsSub x y b).1.length = x.length ∧
    wordsVal (wordsSub x y b).1 + wordsVal y + b.toNat
      = wordsVal x + 2 ^ (64 * x.length) * (wordsSub x y b).2.toNat
  | [], [], b, _ => by simp [wordsSub, wordsVal]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, b, h => by
    obtain ⟨l, e⟩ := wordsSub_spec xs ys (decide (x.toNat < y.toNat + b.toNat)) (by simpa using h)
    refine ⟨by simp [wordsSub, l], ?_⟩
    simp only [wordsSub, wordsVal, List.length_cons]
    rw [Nat.mul_succ, pow_add, mul_comm _ (2 ^ 64), mul_assoc]
    generalize 2 ^ (64 * xs.length) * _ = T at *
    have hx := x.isLt
    have hy := y.isLt
    have hb := Bool.toNat_le b
    have hc : (decide (x.toNat < y.toNat + b.toNat)).toNat
        = if x.toNat < y.toNat + b.toNat then 1 else 0 := by
      split <;> simp [*]
    rw [hc] at e
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    split at e <;> omega

/-- STATUS: The chain of borrows gives `x - y` for `y ≤ x` (numbers of the same number of words). -/
theorem wordsSub_val {x y : List (BitVec 64)} (h : x.length = y.length) (hle : wordsVal y ≤ wordsVal x) :
    wordsVal (wordsSub x y false).1 = wordsVal x - wordsVal y := by
  obtain ⟨l, e⟩ := wordsSub_spec x y false h
  have := wordsVal_lt (wordsSub x y false).1
  rw [l] at this
  cases hb : (wordsSub x y false).2 <;> simp [hb] at e <;> omega

/-- STATUS: For `k ≤ n` of the same number of words, the selection on words gives the odd one of `k` and
`n - k` as `makeOdd` defines it, and the mask of its flag. -/
theorem wordsOdd_eq {n k : List (BitVec 64)} (h : n.length = k.length) (hle : wordsVal k ≤ wordsVal n) :
    wordsVal (wordsOdd n k).1 = (makeOdd (wordsVal n) (wordsVal k)).1 ∧
      (wordsOdd n k).2 = maskOf 64 (makeOdd (wordsVal n) (wordsVal k)).2 := by
  have hb : (k.headD 0).getLsbD 0 = decide (wordsVal k % 2 = 1) := by
    rw [← Nat.testBit_zero, testBit_wordsVal]; cases k <;> rfl
  have hn : ∀ s, ~~~(maskOf 64 s) = maskOf 64 (!s) := by decide
  have l := (wordsSub_spec n k false h).1
  simp only [wordsOdd, hb, hn, selectOr_mask, makeOdd]
  by_cases c : wordsVal k % 2 = 1
  · simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, and_true]
    rw [zipWith_left (by omega)]
  · simp only [c, decide_false, Bool.not_false, ite_false, ite_true, and_true]
    rw [zipWith_right (by omega), wordsSub_val h hle]

/-- STATUS: The OR of the exclusive ors of the words is zero exactly if the two lists (of one length) are
equal. -/
theorem wordsDiff_eq_zero : ∀ {x y : List (BitVec 64)}, x.length = y.length →
    (wordsDiff x y = 0 ↔ x = y)
  | [], [], _ => by simp [wordsDiff]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := wordsDiff_eq_zero (x := xs) (y := ys) (by simpa using h)
    simp only [wordsDiff, List.cons.injEq, ← ih]
    simp [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

/-- Lists of words of one length are equal exactly if their numbers are. -/
theorem wordsVal_inj : ∀ {x y : List (BitVec 64)}, x.length = y.length →
    (wordsVal x = wordsVal y ↔ x = y)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := wordsVal_inj (x := xs) (y := ys) (by simpa using h)
    have hx := x.isLt
    have hy := y.isLt
    rw [List.cons.injEq, ← ih, wordsVal, wordsVal, ← BitVec.toNat_inj]
    omega

example : wordBits [0xf000000000000000#64, 0x5#64] 60 7 = 0x5f#64 := by decide

end NistP
