import Glaze.Links.Statement.Lost
import Glaze.Links.Proof.Hull

/-! # The figures for rows, by exact arithmetic on fractions -/

namespace Glaze.Links

open Finset Glaze.Lasting

theorem lt_up (x : ℚ) (n k : ℕ) {y : ℝ} (hy : y * n = k) (h : x ^ n < 2 ^ k) : (x : ℝ) < 2 ^ y := by
  refine lt_of_pow_lt_pow_left₀ n (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ y), ← Real.rpow_mul (by norm_num), hy, Real.rpow_natCast]
  exact_mod_cast h

theorem lt_down (x : ℚ) (n k : ℕ) {y : ℝ} (hy : y * n = -k) (h : x ^ n * 2 ^ k < 1) : (x : ℝ) < 2 ^ y := by
  refine lt_of_pow_lt_pow_left₀ n (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ y), ← Real.rpow_mul (by norm_num), hy, Real.rpow_neg two_pos.le, Real.rpow_natCast,
    ← one_div, lt_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- The factor on links as a fraction, on the line number `g`. -/
def phiRat (V f q n F g : ℕ) : ℚ :=
  let K : ℚ := 2 ^ 11 / (2 * F + 1)
  1 + V * (((1 + (F + 1) / (2 ^ 11 - F)) ^ n * (2 ^ g * (1 + (q - K ^ g) / (K ^ (g + 1) - K ^ g)))) ^ f - 1)

theorem phiLost_eq (V f n : ℕ) {q F : ℕ} (g : ℕ)
    (h : (1 : ℚ) < 2 ^ 11 / (2 * F + 1) ∧ (2 ^ 11 / (2 * F + 1) : ℚ) ^ g ≤ q ∧ (q : ℚ) < (2 ^ 11 / (2 * F + 1)) ^ (g + 1)) :
    phiLost V f q n 11 F = phiRat V f q n F g := by
  have h1 := (Rat.cast_lt (K := ℝ)).2 h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2.1
  have h3 := (Rat.cast_lt (K := ℝ)).2 h.2.2
  push_cast at h1 h2 h3
  rw [phiLost, hull, floor_logb h1 h2 h3, thetaLost, phiRat]
  push_cast
  rfl

theorem phiMany_eq (V f q n b : ℕ) : phiMany V f q n b = phiLost V f q n b 0 := by
  simp [phiMany, phiLost, theta, thetaLost]

/-- A binomial coefficient that computes fast. -/
def binom (a g : ℕ) : ℕ := a.descFactorial g / g.factorial

theorem choose_eq (a g : ℕ) : a.choose g = binom a g := Nat.choose_eq_descFactorial_div_factorial a g

/-- The factor on the digits of one set-up as a fraction. -/
def psiRat (n F : ℕ) : ℚ := 1 + 9 * ((∑ g ∈ range (n + 1), (binom n g : ℚ) * binom (F + g) g / 2 ^ (g * 11)) ^ 16 - 1)

theorem psi_eq (n F : ℕ) : 1 + 9 * (psi n 11 F ^ 16 - 1) = psiRat n F := by
  simp only [psi, psiRat, choose_eq]
  push_cast
  rfl

theorem pair_eq (c F g : ℕ) : (c * (F + g).choose g / 2 ^ (g * 11) : ℝ) = (c * binom (F + g) g / 2 ^ (g * 11) : ℚ) := by
  rw [choose_eq]
  push_cast
  rfl

theorem manyFigures : ManyFigures := by
  refine ⟨fun V f n b => by simp [phiMany, hull], ?_, ?_, ?_, fun N T h1 h2 h3 => ?_, ?_, ?_⟩
  · rw [phiMany_eq, phiLost_eq _ _ _ 0 (by decide +kernel)]
    exact lt_up _ 10 129 (by norm_num) (by decide +kernel)
  · rw [phiMany_eq, phiLost_eq _ _ _ 1 (by decide +kernel)]
    exact lt_up _ 10 247 (by norm_num) (by decide +kernel)
  · rw [phiMany_eq, phiLost_eq _ _ _ 2 (by decide +kernel)]
    exact lt_up _ 10 383 (by norm_num) (by decide +kernel)
  · rw [phiMany_eq, phiLost_eq _ _ _ 1 (by decide +kernel)]
    have all : ∀ N ∈ range 33, ∀ T ∈ range 33, phiRat (N - T + 1) (T - 1) (2 ^ 20) 31 0 1 ^ 10 < 2 ^ 417 := by decide +kernel
    exact lt_up _ 10 417 (by norm_num) (all N (mem_range.2 (by omega)) T (mem_range.2 (by omega)))
  · have := lt_down (9 * 16 * 2 ^ 20 / 2 ^ (9 * 11)) 5 359 (y := -71.8) (by norm_num) (by decide +kernel)
    push_cast at this
    exact this
  · have := lt_down (9 * 16 * 2 ^ 30 / 2 ^ (10 * 11)) 5 364 (y := -72.8) (by norm_num) (by decide +kernel)
    push_cast at this
    exact this

theorem row_five (F k d p a w : ℕ) {pair factor wide : ℝ} (e1 : pair * (20 : ℕ) = -p) (e2 : factor * (20 : ℕ) = a)
    (e3 : wide * (20 : ℕ) = w)
    (h : ((1 : ℕ) * binom (F + 9) 9 / 2 ^ (9 * 11) : ℚ) ^ 20 * 2 ^ p < 1 ∧ psiRat 31 F ^ 20 < 2 ^ a ∧
      binom (F + (d + 1)) (d + 1) * 2 ^ 99 ≤ 2 ^ ((d + 1) * 11) ∧ psiRat (2 * k - 1 + d) F ^ 20 < 2 ^ w) :
    ((F + 9).choose 9 / 2 ^ (9 * 11) : ℝ) < 2 ^ pair ∧ 1 + 9 * (psi 31 11 F ^ 16 - 1) < 2 ^ factor ∧
    ((F + (d + 1)).choose (d + 1) / 2 ^ ((d + 1) * 11) : ℝ) ≤ 1 / 2 ^ 99 ∧ 1 + 9 * (psi (2 * k - 1 + d) 11 F ^ 16 - 1) < 2 ^ wide := by
  refine ⟨?_, psi_eq 31 F ▸ lt_up _ 20 a e2 h.2.1, ?_, psi_eq _ F ▸ lt_up _ 20 w e3 h.2.2.2⟩
  · have := lt_down _ 20 p e1 h.1
    rwa [← pair_eq, Nat.cast_one, one_mul] at this
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, choose_eq]
    exact_mod_cast h.2.2.1

theorem row_six (q F k d g a c : ℕ) {factor col : ℝ} (e1 : factor * (10 : ℕ) = a) (e2 : col * (10 : ℕ) = -c)
    (h : 2 * (2 * F + 1) < 2 ^ 11 ∧
      ((1 : ℚ) < 2 ^ 11 / (2 * F + 1) ∧ (2 ^ 11 / (2 * F + 1) : ℚ) ^ g ≤ q ∧ (q : ℚ) < (2 ^ 11 / (2 * F + 1)) ^ (g + 1)) ∧
      phiRat 9 16 q (2 * k - 1 + d) F g ^ 10 < 2 ^ a ∧
      ((9 * 16 * q : ℕ) * binom (F + (d + 1)) (d + 1) / 2 ^ ((d + 1) * 11) : ℚ) ^ 10 * 2 ^ c < 1) :
    2 * (2 * F + 1) < 2 ^ 11 ∧ phiLost 9 16 q (2 * k - 1 + d) 11 F < 2 ^ factor ∧
    (9 * 16 * q * (F + (d + 1)).choose (d + 1) / 2 ^ ((d + 1) * 11) : ℝ) < 2 ^ col := by
  refine ⟨h.1, phiLost_eq 9 16 _ g h.2.1 ▸ lt_up _ 10 a e1 h.2.2.1, ?_⟩
  have := lt_down _ 10 c e2 h.2.2.2
  rwa [← pair_eq, Nat.cast_mul, Nat.cast_mul] at this

theorem lostFigures : LostFigures := by
  simp only [LostFigures, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨row_five 1 12 9 1913 55 56 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    row_five 2 12 9 1864 68 70 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    row_five 4 13 9 1790 89 94 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    row_five 8 13 10 1688 122 130 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    row_five 16 12 11 1560 175 186 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    row_five 64 15 13 1250 438 546 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    row_five 128 16 15 1079 715 945 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩,
    row_six _ 1 13 9 2 360 793 (by norm_num) (by norm_num) (by decide +kernel),
    row_six _ 4 13 10 2 391 833 (by norm_num) (by norm_num) (by decide +kernel),
    row_six _ 31 13 12 2 504 883 (by norm_num) (by norm_num) (by decide +kernel),
    row_six _ 7 12 10 1 263 869 (by norm_num) (by norm_num) (by decide +kernel)⟩

end Glaze.Links
