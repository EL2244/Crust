import Pingo.Squares.Proof.Walk

/-! # Controls: one try fewer misses the worst value

For each count `J` there is a value at which the first `J - 1` tries leave no sum of two squares, so the scan with one try
fewer returns three zeros. Each miss has a short reason: a divisor `a ≡ 3 (mod 4)` that is coprime to its cofactor. -/
namespace Pingo.Squares

/-- A number with a divisor `a ≡ 3 (mod 4)` that is coprime to its cofactor is no sum of two squares. -/
theorem not_two {m a : ℕ} (h3 : a % 4 = 3) (hd : a ∣ m) (hc : Nat.Coprime a (m / a)) : ¬∃ u v : ℤ, (m : ℤ) = u ^ 2 + v ^ 2 := by
  rintro ⟨u, v, e⟩
  obtain ⟨c, rfl⟩ := hd
  have ha : a ≠ 0 := by omega
  rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero ha)] at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have h1 : ∃ x y : ℕ, a * c = x ^ 2 + y ^ 2 := ⟨u.natAbs, v.natAbs, by zify; rw [sq_abs, sq_abs]; exact_mod_cast e⟩
  have h2 : ∃ x y : ℕ, a = x ^ 2 + y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff] at h1 ⊢
    intro q hq h4
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqa := Nat.dvd_of_mem_primeFactors hq
    haveI := Fact.mk hp
    have := h1 q (Nat.mem_primeFactors.2 ⟨hp, hqa.mul_right c, mul_ne_zero ha hc0⟩) h4
    rwa [padicValNat.mul ha hc0, padicValNat.eq_zero_of_not_dvd (n := c)
      (fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hqa h)), add_zero] at this
  obtain ⟨x, y, e⟩ := h2
  have : ∀ z : ℕ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z => by
    rcases Nat.even_or_odd' z with ⟨k, rfl | rfl⟩
    · left; rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
    · right; rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
  have hx := this x
  have hy := this y
  omega

/-- The list names such a divisor for each of the first tries. -/
def Blocked (n : ℕ) (c : List ℕ) : Prop := ∀ j < c.length,
  c.getD j 0 % 4 = 3 ∧ c.getD j 0 ∣ n - (Nat.sqrt n - j) ^ 2 ∧ Nat.Coprime (c.getD j 0) ((n - (Nat.sqrt n - j) ^ 2) / c.getD j 0)

theorem misses {n b : ℕ} {c : List ℕ} (h : Blocked n c) (hb : Even b) (hn : (n : ℤ) < 2 ^ b) : scan n b c.length = 0 := by
  refine (returns_proof n b _ hb (Int.natCast_nonneg n) hn).2 fun ⟨j, hj, h1⟩ => ?_
  obtain ⟨h2, h3, h4⟩ := h j hj
  refine not_two h2 h3 h4 ?_
  have : (Nat.sqrt n - j) ^ 2 ≤ n := (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans (Nat.sqrt_le' n)
  have e : first n j = (Nat.sqrt n - j : ℕ) := by unfold first; rw [isqrt_natCast]; omega
  rw [Nat.cast_sub this, Nat.cast_pow, ← e]
  exact h1

theorem not_serves {n b J : ℕ} (h : scan n b J = 0) (hn : (n : ℤ) < 2 ^ b) (h4 : (n : ℤ) % 4 = 1) : ¬Serves b J := by
  intro hs
  have := (hs n (Int.natCast_nonneg n) hn h4).1
  rw [h] at this
  simp at this
  omega

theorem miss20 : scan 305977 20 31 = 0 :=
  misses (n := 305977) (c := [3, 19, 27, 3, 11, 3, 47, 7, 3, 3, 107, 23, 3, 11, 3, 11, 31, 3, 3, 47, 19, 3, 19, 3, 27, 71, 3, 3, 7, 27, 3])
    (by unfold Blocked; decide +kernel) (by decide) (by norm_num)

theorem miss24 : scan 13287913 24 42 = 0 :=
  misses (n := 13287913) (c := [59, 3, 3, 11, 431, 11, 139, 3, 3, 7, 3, 3, 19, 71, 11, 7, 3, 3, 43, 3, 3, 23, 27, 7, 23, 3, 3, 11, 3, 3, 7, 19, 27, 59, 3, 3, 11, 3, 3, 19, 2027, 167])
    (by unfold Blocked; decide +kernel) (by decide) (by norm_num)

theorem miss34 : scan 14808901237 34 97 = 0 :=
  misses (n := 14808901237) (c := [3, 3, 43, 3, 3, 7, 27, 127, 19, 3, 3, 71, 3, 3, 902227, 7, 3923, 11, 3, 3, 31, 3, 3, 11, 12911, 243, 7, 3, 3, 7, 3, 3, 163, 7, 11, 83, 3, 3, 32359, 3, 3, 19, 23, 7, 59, 3, 3, 7, 3, 3, 7, 31, 27, 151, 3, 3, 11, 3, 3, 1607, 27, 7, 47, 3, 3, 19, 3, 3, 7, 23, 478711, 7, 3, 3, 31, 3, 3, 103, 7, 27, 3779, 3, 3, 11, 3, 3, 43, 27, 23, 11, 3, 3, 7, 3, 3, 47, 7])
    (by unfold Blocked; decide +kernel) (by decide) (by norm_num)

/-- In shell 0 the radius 52,647 needs all 34 tries. -/
theorem missRadius : least 0 ≤ 52647 ∧ 52647 ≤ Scores.ends 0 ∧ scan (4 * 52647 * (Scores.ends 0 - 52647) + 1) 34 33 = 0 :=
  ⟨by decide, by decide, misses (n := 2314151533) (c := [7, 11, 3, 11, 3, 3, 31, 3, 23059, 7, 28403, 3, 11, 3, 3, 1039, 3, 27, 447991, 27, 3, 7, 3, 3, 227, 3, 71147, 151, 343, 3, 7, 3, 3])
    (by unfold Blocked; decide +kernel) (by decide) (by norm_num)⟩

/-- **No count can be lowered.** -/
theorem tight : ¬Serves 20 31 ∧ ¬Serves 24 42 ∧ ¬Serves 34 97 :=
  ⟨not_serves (n := 305977) miss20 (by norm_num) (by norm_num), not_serves (n := 13287913) miss24 (by norm_num) (by norm_num),
    not_serves (n := 14808901237) miss34 (by norm_num) (by norm_num)⟩

/-- A walk that is too short misses two squares that are there: `18 = 3² + 3²` takes five steps. -/
theorem shortWalk : (walk 0 18 4 ⟨false, 0⟩).found = false ∧ (walk 0 18 5 ⟨false, 0⟩).found = true := by
  decide +kernel

/-- Without the rule `n ≡ 1 (mod 4)` no count serves: 7 is no sum of three squares. -/
theorem seven (J : ℕ) : ¬Roots (scan 7 4 J) 7 := by
  rintro ⟨h, h0⟩
  rw [Fin.sum_univ_three] at h
  have b : ∀ i, scan 7 4 J i ≤ 2 := fun i => by
    have : scan 7 4 J i ^ 2 ≤ 7 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (scan 7 4 J 0), sq_nonneg (scan 7 4 J 1), sq_nonneg (scan 7 4 J 2)]
    nlinarith [h0 i]
  have h1 := h0 0; have h2 := h0 1; have h3 := h0 2; have h4 := b 0; have h5 := b 1; have h6 := b 2
  generalize scan 7 4 J 0 = x at *
  generalize scan 7 4 J 1 = y at *
  generalize scan 7 4 J 2 = z at *
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp at h

end Pingo.Squares
