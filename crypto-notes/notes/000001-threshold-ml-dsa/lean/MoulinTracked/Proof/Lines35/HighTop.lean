import MoulinTracked.Proof.Lines35.HighD
import MoulinTracked.Proof.Lines35.KernTop
import MoulinTracked.Proof.Lines35.SpecLog

namespace MoulinTracked.Proof.Lines35.High

lemma exp_nat_le {n m : ℕ} (h : (2.7182818286 : ℚ) ^ n ≤ 2 ^ m) : Real.exp n ≤ 2 ^ m := by
  have h' := rc h
  push_cast at h'
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le n).trans h'

theorem rem_bd : NormLt rem 2 (1 / 2 ^ 111) :=
  rem_lt (gA := 2 ^ 162) (gB := 2 ^ 21)
    (Kern.genA.trans (by exact_mod_cast exp_nat_le (n := 112) (by decide +kernel)))
    (Kern.genB.trans (by exact_mod_cast exp_nat_le (n := 14) (by decide +kernel)))
    (by
      have h : (1 / 2 ^ 244 * 2 ^ 21 + 1 / 2 ^ 387 * 2 ^ 162 + (1 / 2 ^ 118) ^ 2 : ℚ) < (1 / 2 ^ 111) ^ 2 := by decide +kernel
      have h' := rcl h
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h' ⊢
      exact h')

theorem high_bd : NormLt high 2 (1 / 2 ^ 110) := high_lt rem_bd (by norm_num) (by norm_num)

theorem high_le : NormLe high 2 110000 := by
  refine high_bd.le.trans (le_of_eq ?_)
  rw [show (-((110000 : ℕ) : ℝ) / 1000) = -((110 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  push_cast
  rw [one_div]

end MoulinTracked.Proof.Lines35.High
