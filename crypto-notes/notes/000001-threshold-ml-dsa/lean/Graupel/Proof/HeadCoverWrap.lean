import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Finset Real

theorem nat_lo : (63101000000 : ℝ) ≤ natScale := by norm_num [natScale, natUnits]
theorem nat_hi : natScale ≤ (63102000000 : ℝ) := by norm_num [natScale, natUnits]
theorem nat_pos : (0 : ℝ) < natScale := by linarith [nat_lo]
theorem exp_le_pow (n : ℕ) {s : ℝ} (h : s ≤ -n) : exp s ≤ (36788 / 100000) ^ n := by
  refine (exp_le_exp.2 (h.trans_eq (mul_neg_one _).symm)).trans ?_
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) n
theorem turn_le : exp (-(349707832321 / natScale)) ≤ 1 / 2 :=
  (exp_le_pow 1 (by rw [neg_le_neg_iff, le_div_iff₀ nat_pos]; push_cast; linarith [nat_hi])).trans (by norm_num)
theorem back_le : exp (349707832321 / natScale) ≤ 729 := by
  have : exp (349707832321 / natScale) ≤ exp ((6 : ℕ) * 1) :=
    exp_le_exp.2 (by rw [div_le_iff₀ nat_pos]; push_cast; linarith [nat_lo])
  rw [exp_nat_mul] at this
  exact this.trans ((pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 6).trans (by norm_num))
theorem le_base : 1 / natScale ≤ base := by
  have h := turn_le
  have e := exp_pos (-(349707832321 / natScale))
  rw [base, show (769 : ℝ) ^ 4 = 349707832321 by norm_num]
  exact one_div_le_one_div_of_le (mul_pos nat_pos (by linarith)) (by nlinarith [nat_pos])
theorem base_pos : 0 < base := (one_div_pos.2 nat_pos).trans_le le_base

theorem inside {b : ℝ} (h1 : -43000000000 ≤ b) (h2 : b ≤ 356500000000) : b / natScale ∈ Set.Icc (-0.69 : ℝ) 5.65 :=
  ⟨by rw [le_div_iff₀ nat_pos]; linarith [nat_lo], by rw [div_le_iff₀ nat_pos]; linarith [nat_lo]⟩
theorem model_eq (b : ℤ) : model b = shape (b % 349707832321) := rfl
variable (hC : Curve)
include hC
theorem rising_near {x : ℝ} (h : x ∈ Set.Icc (-0.69 : ℝ) 5.65) : 99 / 100 ≤ rising x ∧ rising x ≤ 101 / 100 := by
  obtain ⟨a, -, b, -⟩ := hC x h
  obtain ⟨a1, a2⟩ := abs_le.1 a; obtain ⟨b1, b2⟩ := abs_le.1 b
  exact ⟨by linarith, by linarith⟩
theorem shape_le {b : ℤ} (h1 : 0 ≤ b) (h2 : b < 349707832321) :
    0 ≤ shape b ∧ shape b ≤ base * exp (-(b / natScale)) * rising (b / natScale) ∧ shape b ≤ base * exp (-(b / natScale)) * (101 / 100) := by
  have g1 : (0 : ℝ) ≤ b := by exact_mod_cast h1
  have g2 : (b : ℝ) < 349707832321 := by exact_mod_cast h2
  obtain ⟨r1, r2⟩ := rising_near hC (inside (b := b) (by linarith) (by linarith))
  have w := mul_pos base_pos (exp_pos (-(b / natScale)))
  have n : 0 < 1 / (2 * natScale) := one_div_pos.2 (by linarith [nat_pos])
  have u : shape b ≤ base * exp (-(b / natScale)) * rising (b / natScale) := by rw [shape]; split_ifs <;> linarith
  refine ⟨?_, u, u.trans (mul_le_mul_of_nonneg_left r2 w.le)⟩
  rw [shape]; split_ifs with z
  · have := le_base
    simp only [z, Int.cast_zero, zero_div, neg_zero, exp_zero, mul_one] at r1 ⊢
    rw [← one_div_mul_one_div]; nlinarith [base_pos]
  · nlinarith
theorem model_le {b : ℤ} (h1 : -43000000000 ≤ b) (h2 : b ≤ 356500000000) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : 349707832321 ≤ b → 1 ≤ s) : model b ≤ base * exp (-(b / natScale)) * (rising (b / natScale) + 800 * s) := by
  obtain ⟨r1, r2⟩ := rising_near hC (inside (b := b) (by exact_mod_cast h1) (by exact_mod_cast h2))
  have w := mul_pos base_pos (exp_pos (-(b / natScale)))
  obtain ⟨-, u, v⟩ := shape_le hC (b := b % 349707832321) (by omega) (by omega)
  rw [model_eq]
  rcases lt_or_ge b 0 with a | a
  · rw [show b % 349707832321 = b + 349707832321 by omega] at v ⊢
    push_cast at v
    rw [add_div, neg_add, exp_add, ← mul_assoc] at v
    nlinarith [mul_le_mul_of_nonneg_left turn_le w.le, mul_nonneg w.le s0]
  rcases lt_or_ge b 349707832321 with c | c
  · rw [show b % 349707832321 = b by omega] at u ⊢
    nlinarith [mul_nonneg w.le s0]
  · rw [show b % 349707832321 = b - 349707832321 by omega] at v ⊢
    push_cast at v
    rw [sub_div, neg_sub, sub_eq_neg_add (349707832321 / natScale), exp_add, ← mul_assoc] at v
    nlinarith [mul_le_mul_of_nonneg_left back_le w.le, mul_le_mul_of_nonneg_left (s1 c) w.le]
theorem le_model {b : ℤ} (h1 : -43000000000 ≤ b) (h2 : b ≤ 356500000000) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : b ≤ 0 ∨ 349707832321 ≤ b → 1 ≤ s) :
    base * exp (-(b / natScale)) * (rising (b / natScale) - 101 / 100 * s) ≤ model b := by
  obtain ⟨r1, r2⟩ := rising_near hC (inside (b := b) (by exact_mod_cast h1) (by exact_mod_cast h2))
  have w := mul_pos base_pos (exp_pos (-(b / natScale)))
  rw [model_eq]
  by_cases a : b ≤ 0 ∨ 349707832321 ≤ b
  · exact (mul_nonpos_of_nonneg_of_nonpos w.le (by linarith [s1 a])).trans (shape_le hC (by omega) (by omega)).1
  · rw [show b % 349707832321 = b by omega, shape, if_neg (by omega)]
    nlinarith [mul_nonneg w.le s0]
end Graupel.Proof.Head.Cov
