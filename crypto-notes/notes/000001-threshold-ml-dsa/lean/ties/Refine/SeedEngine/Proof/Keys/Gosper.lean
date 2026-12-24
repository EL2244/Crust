import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
/-! # Gosper's step gives the next number with as many set bits -/
namespace Refine.SeedEngine.Proof.Gosper

/-- The number of set bits. -/
def ones (n : ℕ) : ℕ := if n = 0 then 0 else n % 2 + ones (n / 2)
theorem ones_zero : ones 0 = 0 := by rw [ones]; rfl
theorem ones_eq (n : ℕ) : ones n = n % 2 + ones (n / 2) := by
  rw [ones]
  split
  · subst n; simp [ones_zero]
  · rfl
theorem ones_split (k a b : ℕ) (h : a < 2 ^ k) : ones (2 ^ k * b + a) = ones b + ones a := by
  induction k generalizing a with
  | zero => obtain rfl : a = 0 := by omega
            simp [ones_zero]
  | succ k ih =>
    rw [pow_succ] at h
    rw [ones_eq, ones_eq a, pow_succ, show (2 ^ k * 2 * b + a) / 2 = 2 ^ k * b + a / 2 by rw [Nat.mul_right_comm]; omega,
      ih _ (by omega), show (2 ^ k * 2 * b + a) % 2 = a % 2 by rw [Nat.mul_right_comm]; omega]
    omega
theorem ones_card (m U : ℕ) (h : U < 2 ^ m) : ((Finset.range m).filter fun j => U.testBit j).card = ones U := by
  rw [Finset.card_filter]
  induction m generalizing U with
  | zero => obtain rfl : U = 0 := by omega
            simp [ones_zero]
  | succ m ih =>
    rw [pow_succ] at h
    rw [Finset.sum_range_succ', ones_eq, ← ih (U / 2) (by omega)]
    simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
    split <;> omega
theorem ones_le (k a : ℕ) : (a < 2 ^ k → ones a ≤ k) ∧ (a + 1 < 2 ^ k → ones a < k) := by
  induction k generalizing a with
  | zero => exact ⟨fun h => by obtain rfl : a = 0 := by omega
                               simp [ones_zero], fun h => by omega⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (a / 2)
    rw [ones_eq, pow_succ]
    omega
theorem ones_pos (a : ℕ) (h : 0 < a) : 0 < ones a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rw [ones_eq]
    have := ih (a / 2) (by omega)
    omega
theorem ones_full (r : ℕ) : ones (2 ^ r - 1) = r := by
  induction r with
  | zero => simp [ones_zero]
  | succ r ih =>
    have : 0 < 2 ^ r := by positivity
    rw [ones_eq, pow_succ, show (2 ^ r * 2 - 1) / 2 = 2 ^ r - 1 by omega, ih]
    omega

/-- A number that is not zero ends in a zero bit, a run of r + 1 set bits and t zero bits. -/
theorem shape (u : ℕ) (h : 0 < u) : ∃ t r a, u + 2 ^ t = 2 ^ (t + r + 1) * (2 * a + 1) ∧ u = 2 ^ t * (2 ^ (r + 1) * (2 * a) + (2 ^ (r + 1) - 1)) := by
  obtain ⟨t, m, ⟨b, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  obtain ⟨r, m, ⟨a, rfl⟩, e⟩ := Nat.exists_eq_two_pow_mul_odd (n := b + 1) (by omega)
  have : 0 < 2 ^ r := by positivity
  refine ⟨t, r, a, ?_, ?_⟩
  · rw [← mul_add_one, show 2 * b + 1 + 1 = 2 * (b + 1) by ring, e]; ring
  · congr 1
    rw [pow_succ]
    have : 2 ^ r * (2 * a + 1) = 2 ^ r * (2 * a) + 2 ^ r := by ring
    rw [Nat.mul_right_comm]
    omega

/-- The next number with as many set bits. -/
theorem next_same (t r a u : ℕ) (e : u + 2 ^ t = 2 ^ (t + r + 1) * (2 * a + 1))
    (e' : u = 2 ^ t * (2 ^ (r + 1) * (2 * a) + (2 ^ (r + 1) - 1))) :
    ones (u + 2 ^ t + (2 ^ r - 1)) = ones u ∧ ∀ v, u < v → v < u + 2 ^ t + (2 ^ r - 1) → ones v ≠ ones u := by
  have pt : 0 < 2 ^ t := by positivity
  have pr : 0 < 2 ^ r := by positivity
  have le : 2 ^ r ≤ 2 ^ (t + r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have o1 : ones (2 * a) = ones a := by rw [ones_eq]; simp
  have o2 : ones (2 * a + 1) = ones a + 1 := by rw [ones_eq, show (2 * a + 1) / 2 = a by omega]; omega
  have low : ∀ d < 2 ^ t, ones (u + d) = ones a + (r + 1) + ones d := fun d hd => by
    rw [e', ones_split _ _ _ hd, ones_split _ _ _ (by have : 0 < 2 ^ (r + 1) := by positivity
                                                      omega), o1, ones_full]
  have high : ∀ d < 2 ^ r, ones (u + 2 ^ t + d) = ones a + 1 + ones d := fun d hd => by
    rw [e, ones_split _ _ _ (by omega), o2]
  have h0 : ones u = ones a + (r + 1) := by simpa [ones_zero] using low 0 pt
  refine ⟨by rw [high _ (by omega), ones_full]; omega, fun v h1 h2 => ?_⟩
  by_cases c : v < u + 2 ^ t
  · have := low (v - u) (by omega)
    have := ones_pos (v - u) (by omega)
    rw [show u + (v - u) = v by omega] at *
    omega
  · have := high (v - (u + 2 ^ t)) (by omega)
    have := (ones_le r (v - (u + 2 ^ t))).2 (by omega)
    rw [show u + 2 ^ t + (v - (u + 2 ^ t)) = v by omega] at *
    omega

/-- The lowest set bit. -/
theorem lowest (t m : ℕ) (h : 2 ^ t * (2 * m + 1) < 2 ^ 64) :
    2 ^ t * (2 * m + 1) &&& (2 ^ 64 - 2 ^ t * (2 * m + 1)) % 2 ^ 64 = 2 ^ t := by
  have pt : 0 < 2 ^ t := by positivity
  have e : 2 ^ t * (2 * m + 1) = 2 ^ (t + 1) * m + 2 ^ t := by ring
  have ht : t < 64 := by
    by_contra c
    have : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have lt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  refine Nat.eq_of_testBit_eq fun j => ?_
  have s := Nat.testBit_two_pow_sub_succ (x := 2 ^ (t + 1) * m + (2 ^ t - 1)) (n := 64) (by omega) j
  rw [show 2 ^ (t + 1) * m + (2 ^ t - 1) + 1 = 2 ^ (t + 1) * m + 2 ^ t by omega] at s
  rw [Nat.testBit_and, s, Nat.testBit_two_pow_mul_add _ lt, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases c : j < t + 1
  · by_cases c' : t = j
    · subst c'; simp [ht]
    · simp [c, c']
  · cases m.testBit (j - (t + 1)) <;> simp [c, show t ≠ j by omega]

theorem trailing (t : ℕ) (h : t < 64) : (List.range 64).findIdx (2 ^ t).testBit = t := by
  rw [List.findIdx_eq (by simpa using h)]
  simp only [List.getElem_range, Nat.testBit_two_pow]
  exact ⟨by simp, fun j hj => by simp; omega⟩

/-- The bits that change, moved down. -/
theorem moved (t r a : ℕ) :
    ((2 ^ t * (2 ^ (r + 1) * (2 * a) + (2 ^ (r + 1) - 1)) ^^^ 2 ^ (t + r + 1) * (2 * a + 1)) >>> 2) >>> t = 2 ^ r - 1 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  have p : 0 < 2 ^ (r + 1) := by positivity
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 2 + (t + j) - t = j + 2 by omega]
  rcases lt_trichotomy (j + 2) (r + 1) with c | c | c
  · simp [c, show ¬ t + r + 1 ≤ 2 + (t + j) by omega, show j < r by omega, show t ≤ 2 + (t + j) by omega]
  · simp [c, show t + r + 1 ≤ 2 + (t + j) by omega, show j < r by omega, show t ≤ 2 + (t + j) by omega,
      show 2 + (t + j) - (t + r + 1) = 0 by omega]
  · obtain ⟨i, hi⟩ : ∃ i, j + 2 - (r + 1) = i + 1 := ⟨j + 2 - (r + 1) - 1, by omega⟩
    simp [show ¬ j + 2 < r + 1 by omega, show t + r + 1 ≤ 2 + (t + j) by omega, show ¬ j < r by omega, show t ≤ 2 + (t + j) by omega,
      show 2 + (t + j) - (t + r + 1) = i + 1 by omega, hi, Nat.testBit_succ, show (2 * a + 1) / 2 = a by omega]

/-- **Gosper's step.** -/
theorem gosper (u low z x : ℕ) (h0 : 0 < u) (h : u < 2 ^ 64) (hl : low = u &&& (2 ^ 64 - u) % 2 ^ 64)
    (hz : z = (List.range 64).findIdx low.testBit) (hx : x = (u + low) ||| ((u ^^^ (u + low)) >>> 2) >>> z) :
    z < 64 ∧ u < x ∧ ones x = ones u ∧ ∀ v, u < v → v < x → ones v ≠ ones u := by
  obtain ⟨t, r, a, e, e'⟩ := shape u h0
  have pt : 0 < 2 ^ t := by positivity
  have pr : 0 < 2 ^ r := by positivity
  have odd : u = 2 ^ t * (2 * (2 ^ (r + 1) * a + (2 ^ r - 1)) + 1) := by
    rw [e']; congr 1
    rw [Nat.mul_left_comm, pow_succ]; omega
  have ht : t < 64 := by
    by_contra c
    have : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_mul_of_pos_right (2 ^ t) (show 0 < 2 * (2 ^ (r + 1) * a + (2 ^ r - 1)) + 1 by omega)
    omega
  obtain rfl : low = 2 ^ t := by rw [hl, odd]; exact lowest _ _ (odd ▸ h)
  obtain rfl : z = t := by rw [hz, trailing t ht]
  have m := moved z r a
  rw [← e, ← e'] at m
  have le : 2 ^ r ≤ 2 ^ (z + r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain rfl : x = u + 2 ^ z + (2 ^ r - 1) := by rw [hx, m, e, Nat.two_pow_add_eq_or_of_lt (by omega)]
  exact ⟨ht, by omega, next_same z r a u e e'⟩

end Refine.SeedEngine.Proof.Gosper
