import Moulin.Proof.Lines.Noise.Digits35

open Finset
open scoped Classical

namespace Moulin.Proof.Lines.Noise35

open Moulin.Proof.Window Moulin.Proof.Window.NumA

lemma expneg_le {x : ℚ} (h0 : 0 ≤ x) (hp : 0 < tay x) : Real.exp (-(x : ℝ)) ≤ 1 / (tay x : ℝ) := by
  rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by exact_mod_cast hp) (tay_le h0)
lemma le_expneg {x : ℚ} (h0 : 0 ≤ x / 8) (h1 : x / 8 ≤ 1) : 1 / (tayU (x / 8) : ℝ) ^ 8 ≤ Real.exp (-(x : ℝ)) := by
  have e : Real.exp (x : ℝ) = Real.exp ((x / 8 : ℚ) : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.exp_neg, ← one_div, e]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le (le_tayU h0 h1) 8)

end Moulin.Proof.Lines.Noise35
