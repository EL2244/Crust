import NistP.Scalar.WindowMul

/-!
# Digits from the string of signs, and merged digits

Code reads the digits from `u = (K >>> 1) + 2 ^ (t - 1)` (`signBits t K`): the `w` bits `h` of `u` at bit
`p` give the digit `2 h - (2 ^ w - 1)`, the top one included.

With merged digits a window of width `w₁ + w₂` is `2 ^ w₁ a + b`; the points `a (2 ^ w₁ P) + b P` of all
windows are made side by side from two small tables before the chain starts, which then has half as many
additions if `w₁ = w₂`.  The string of signs is that of Hamburg (ePrint 2012/309).  Sums of two entries made
beforehand, for a comb and under one inversion: Lim and Hwang (ICISC 1999; Guide to ECC, Note 3.46).
-/
namespace NistP

/-- STATUS: The `w` bits `h` at bit `p` of the string of signs give the digit as `2 h + 1 - 2 ^ w`; for
the top window this is the (positive) top digit. -/
theorem digit_of_signBits {t K p w : ℕ} :
    (p + w < t → 2 * (bitsAt (signBits t K) p w : ℤ) + 1 - 2 ^ w = oddDigit K p w) ∧
    (p + w = t → 1 ≤ w → K < 2 ^ t →
      2 * (bitsAt (signBits t K) p w : ℤ) + 1 - 2 ^ w = oddPrefix K p) := by
  have e : 2 * (bitsAt (signBits t K) p w : ℤ) + 1 - 2 ^ w = oddDigit (K + 2 ^ t) p w := by
    rw [oddDigit_eq, bitsAt, bitsAt, signBits, ← Nat.shiftRight_add, Nat.add_comm 1]
  rw [e]
  exact ⟨oddDigit_add_pow, fun h hw hK => by subst h; exact oddDigit_top hK hw⟩

/-- STATUS: Sign and index from the `w` bits `h` above bit `p`: the digit is negative if
`h < 2 ^ (w - 1)`, and the index is `2 ^ (w - 1) - 1 - h` then and `h - 2 ^ (w - 1)` otherwise. -/
theorem index_of_bits (K p : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    let h := bitsAt K (p + 1) w
    oddNeg K p w = decide (h < 2 ^ (w - 1)) ∧
      oddIndex K p w = if h < 2 ^ (w - 1) then 2 ^ (w - 1) - 1 - h else h - 2 ^ (w - 1) := by
  intro h
  obtain ⟨a, b⟩ := oddDigit_index K p hw
  rw [oddDigit_eq] at a
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hc : (2 : ℤ) ^ (v + 1) = 2 * ((2 ^ v : ℕ) : ℤ) := by push_cast; ring
  rw [hc] at a
  simp only [Nat.add_sub_cancel] at b ⊢
  change 2 * (h : ℤ) + 1 - _ = _ at a
  generalize 2 ^ v = X at *
  cases hs : oddNeg K p (v + 1) <;> simp only [hs, sgn] at a
  · have : ¬ h < X := by simp at a; omega
    simp only [this, decide_false, ite_false, true_and]; simp at a; omega
  · have : h < X := by simp at a; omega
    simp only [this, decide_true, ite_true, true_and]; simp at a; omega

/-- STATUS: The sum `2 ^ w₁ a + b` of two table entries, `a` and `b` odd and below `2 ^ w₂` and `2 ^ w₁`
in size, is not exceptional for `n ≥ 2 ^ (w₁ + w₂)`, whatever the digits are (also in lanes that no window
uses). -/
theorem merge_ok {n w₁ w₂ : ℕ} {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (h₂ : |a| < 2 ^ w₂)
    (h₁ : |b| < 2 ^ w₁) (hn : 2 ^ (w₁ + w₂) ≤ n) : AddOkZ n (2 ^ w₁ * a) b := by
  have hW : (0 : ℤ) < 2 ^ w₁ := by positivity
  have ha1 : 1 ≤ |a| := Int.one_le_abs (by omega)
  have e : |2 ^ w₁ * a| = 2 ^ w₁ * |a| := by rw [abs_mul, abs_of_pos hW]
  have lo : |b| < |2 ^ w₁ * a| := by rw [e]; nlinarith
  have hn' : (2 : ℤ) ^ w₁ * 2 ^ w₂ ≤ n := by rw [← pow_add]; exact_mod_cast hn
  refine addOkZ_of_small (mul_ne_zero hW.ne' (by omega)) (by omega) (fun h => ?_) (fun h => ?_) ?_
  · rw [h] at lo; exact lt_irrefl _ lo
  · rw [h, abs_neg] at lo; exact lt_irrefl _ lo
  · rw [e]; nlinarith

section Group
variable {G : Type*} [AddCommGroup G] {P : G} {n : ℕ}

/-- STATUS: A merged window, for `w₁, w₂ ≥ 1` and `P` of order `n ≥ 2 ^ (w₁ + w₂)`: the entry `a` of the table of
`2 ^ w₁ P` and the entry `b` of the table of `P` are added without exception, and the sum is the digit of width
`w₁ + w₂` times `P`. -/
theorem merged_window (hP : addOrderOf P = n) (K p : ℕ) {w₁ w₂ : ℕ} (h₁ : 1 ≤ w₁) (h₂ : 1 ≤ w₂)
    (hn : 2 ^ (w₁ + w₂) ≤ n) :
    AddOk (oddDigit K (p + w₁) w₂ • 2 ^ w₁ • P) (oddDigit K p w₁ • P) ∧
      oddDigit K (p + w₁) w₂ • 2 ^ w₁ • P + oddDigit K p w₁ • P = oddDigit K p (w₁ + w₂) • P := by
  have e : oddDigit K (p + w₁) w₂ • 2 ^ w₁ • P = (2 ^ w₁ * oddDigit K (p + w₁) w₂) • P := by
    rw [smul_comm, two_pow_nsmul_zsmul]
  rw [e, ← addOkZ_iff hP, ← add_smul, ← oddDigit_merge]
  exact ⟨merge_ok (oddDigit_odd _ _ h₂) (oddDigit_odd _ _ h₁) (oddDigit_abs_lt _ _ _)
    (oddDigit_abs_lt _ _ _) hn, rfl⟩

/-- STATUS: The top merged window, for `K < 2 ^ (p + w₁ + w₂)`: the same with the positive top digit. -/
theorem merged_top (hP : addOrderOf P = n) {K p w₁ w₂ : ℕ} (h₁ : 1 ≤ w₁) (h₂ : 1 ≤ w₂)
    (hK : K < 2 ^ (p + w₁ + w₂)) (hn : 2 ^ (w₁ + w₂) ≤ n) :
    AddOk ((oddPrefix K (p + w₁) : ℤ) • 2 ^ w₁ • P) (oddDigit K p w₁ • P) ∧
      (oddPrefix K (p + w₁) : ℤ) • 2 ^ w₁ • P + oddDigit K p w₁ • P = (oddPrefix K p : ℤ) • P := by
  have e : (oddPrefix K (p + w₁) : ℤ) • 2 ^ w₁ • P = (2 ^ w₁ * (oddPrefix K (p + w₁) : ℤ)) • P := by
    rw [smul_comm, two_pow_nsmul_zsmul]
  rw [e, ← addOkZ_iff hP, ← add_smul, ← oddPrefix_step]
  refine ⟨merge_ok (by exact_mod_cast oddPrefix_odd _ _) (oddDigit_odd _ _ h₁) ?_
    (oddDigit_abs_lt _ _ _) hn, rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast oddPrefix_lt h₂ hK

/-- STATUS: The merged point from sizes and signs: with `a = ±a'` and `b = ±b'`, adding `a' Q` and `±b' P`
(minus if the signs differ) and then negating if `a` is negative gives `a Q + b P`, and that addition is
exceptional only if the plain one is. -/
theorem merged_by_sizes {Q : G} (a' b' : ℤ) (s t : Bool)
    (h : AddOk ((sgn s * a') • Q) ((sgn t * b') • P)) :
    AddOk (a' • Q) (sgn (s ^^ t) • b' • P) ∧
      sgn s • (a' • Q + sgn (s ^^ t) • b' • P) = (sgn s * a') • Q + (sgn t * b') • P := by
  cases s <;> cases t <;> simp only [sgn, Bool.xor_self, Bool.false_xor, Bool.xor_false,
    Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul, one_smul, neg_smul] at h ⊢
  · exact ⟨h, trivial⟩
  · exact ⟨h, trivial⟩
  · exact ⟨by simpa using h.neg_left.neg_right, by simp [add_comm]⟩
  · exact ⟨by simpa using h.neg_left.neg_right, by simp [add_comm]⟩

end Group

/-- A table of sixteen odd multiples in the order in which four lanes make them: `2 i + 1` stands at place
`i`, or at `i ^^^ 3` where bit 2 of `i` is set. -/
theorem place_of_index : ∀ i < 16,
    [1, 3, 5, 7, 15, 13, 11, 9, 17, 19, 21, 23, 31, 29, 27, 25][i ^^^ 3 * (i >>> 2 &&& 1)]? = some (2 * i + 1) := by
  decide

example : oddDigit 1234567 0 10 = 32 * oddDigit 1234567 5 5 + oddDigit 1234567 0 5 := by decide

end NistP
