import MoulinTracked.Proof.Lines18.HighD
import MoulinTracked.Proof.Lines18.KernTop
import MoulinTracked.Proof.Lines18.SpecLog

namespace MoulinTracked.Proof.Lines18.High

lemma exp_nat_le {n m : ℕ} (h : (2.7182818286 : ℚ) ^ n ≤ 2 ^ m) : Real.exp n ≤ 2 ^ m := by
  have h' := rc h
  push_cast at h'
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le n).trans h'

theorem rem_113 : NormLt rem 2 (1 / 2 ^ 113) :=
  rem_lt (gA := 2 ^ 462) (gB := 2 ^ 28)
    (Kern.genA.trans (by exact_mod_cast exp_nat_le (n := 320) (by decide +kernel)))
    (Kern.genB.trans ((Real.exp_le_exp.2 (by norm_num)).trans (exp_nat_le (n := 19) (by decide +kernel))))
    (by
      have h : (1 / 2 ^ 256 * 2 ^ 28 + 1 / 2 ^ 768 * 2 ^ 462 + (1 / 2 ^ 114) ^ 2 : ℚ) < (1 / 2 ^ 113) ^ 2 := by decide +kernel
      have h' := rcl h
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h' ⊢
      exact h')

theorem high_112 : NormLt high 2 (1 / 2 ^ 112) := high_lt rem_113 (by norm_num) (by norm_num)

theorem high_le : NormLe high 2 112000 := by
  refine high_112.le.trans (le_of_eq ?_)
  rw [show (-((112000 : ℕ) : ℝ) / 1000) = -((112 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  push_cast
  rw [one_div]

end MoulinTracked.Proof.Lines18.High
