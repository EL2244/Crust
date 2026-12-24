import Moulin.Model.Renyi.Defs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Nat

namespace Moulin.Proof.Renyi.Num

theorem aRK_nonneg (d : ℕ → ℝ) (r K : ℕ) : 0 ≤ aRK d r K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _

theorem sum_even (f : ℕ → ℝ) (hf : ∀ k, Odd k → f k = 0) (j : ℕ) :
    ∑ k ∈ range (2 * j + 1), f k = ∑ i ∈ range (j + 1), f (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf (2 * j + 1) (odd_two_mul_add_one j), sum_range_succ (n := j + 1)]
    simp [mul_add]

def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | f + 1, y => newton n f ((y + n / y) / 2)

def sqC (x : ℚ) : ℚ :=
  let s := (64 + x.den.log2 - x.num.toNat.log2) / 2
  let n := (x.num.toNat <<< (2 * s)) / x.den + 1
  ((newton n 12 (1 <<< (n.log2 / 2 + 1)) + 1 : ℕ) : ℚ) / 2 ^ s

def sq (x : ℚ) : ℚ := if x ≤ 0 then 0 else if x ≤ sqC x * sqC x then sqC x else x + 1

theorem sqC_nonneg (x : ℚ) : 0 ≤ sqC x := by unfold sqC; positivity

theorem sqrt_le_sq (x : ℚ) : √(x : ℝ) ≤ (sq x : ℝ) := by
  unfold sq
  split_ifs with h h'
  · have : (x : ℝ) ≤ 0 := by exact_mod_cast h
    simp [Real.sqrt_eq_zero_of_nonpos this]
  · have h0 : (0 : ℝ) ≤ sqC x := by exact_mod_cast sqC_nonneg x
    have h1 : (x : ℝ) ≤ sqC x * sqC x := by exact_mod_cast h'
    exact Real.sqrt_le_iff.2 ⟨h0, by nlinarith⟩
  · have h0 : (0 : ℝ) < x := by exact_mod_cast not_le.1 h
    push_cast
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem sqrt_le_sq' {t : ℝ} {x : ℚ} (h : t ≤ x) : √t ≤ (sq x : ℝ) :=
  (Real.sqrt_le_sqrt h).trans (sqrt_le_sq x)

end Moulin.Proof.Renyi.Num
