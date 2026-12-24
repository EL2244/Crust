import Graupel.Proof.Rejection.HermOrth
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset Polynomial
open scoped Nat

namespace Mldsa.LawG.Num.Kap

def ch (n k : ℕ) : ℕ := n.descFactorial k / k !
def gm (i m : ℕ) : ℕ := (2 * i).descFactorial (2 * m) * (2 * (i - m) - 1)‼
def ee (j m : ℕ) : ℤ := ∑ i ∈ range (j + 1), (-1) ^ (j - i) * ((ch j i * gm i m : ℕ) : ℤ)
def co (n m j : ℕ) : ℕ := ch n j * (ee j m).natAbs

lemma ch_eq (n k : ℕ) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

lemma intg (k : ℕ) (P : ℝ[X]) : Integrable (fun y => He' k y * P.eval y) gaussian₁ := by
  have := integrable_poly (Hp k * P)
  simpa [He_eq_eval, eval_mul] using this

lemma intY (k j : ℕ) (B : ℝ) : Integrable (fun y => He' k y * (B + (y ^ 2 - 1)) ^ j) gaussian₁ := by
  have := intg k ((C B + (X ^ 2 - 1) : ℝ[X]) ^ j)
  refine this.congr (ae_of_all _ fun y => ?_)
  show _ * Polynomial.eval y _ = _
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]

lemma int_pow_He (i m : ℕ) : ∫ y, He' (2 * m) y * y ^ (2 * i) ∂gaussian₁ = (gm i m : ℝ) := by
  have h := integral_He_mul (2 * m) (X ^ (2 * i))
  rw [iterate_derivative_X_pow_eq_C_mul] at h
  simp only [eval_pow, eval_X, eval_mul, eval_C] at h
  rw [h, integral_const_mul, ← Nat.mul_sub, (herm_moments (i - m)).1, gm]
  push_cast; rfl

lemma int_Y_He (j m : ℕ) : ∫ y, He' (2 * m) y * (y ^ 2 - 1) ^ j ∂gaussian₁ = (ee j m : ℝ) := by
  have e : ∀ y : ℝ, He' (2 * m) y * (y ^ 2 - 1) ^ j =
      ∑ i ∈ range (j + 1), ((-1) ^ (j - i) * (j.choose i : ℝ)) * (He' (2 * m) y * y ^ (2 * i)) := by
    intro y
    rw [sub_eq_add_neg, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_mul]; ring
  simp_rw [e]
  rw [integral_finsetSum]
  · unfold ee
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, int_pow_He, ch_eq]; ring
  · intro i _
    refine Integrable.const_mul ?_ _
    simpa only [eval_pow, eval_X] using intg (2 * m) (X ^ (2 * i))

noncomputable def II (n m : ℕ) (B : ℝ) : ℝ := ∫ y, He' (2 * m) y * (B + (y ^ 2 - 1)) ^ n ∂gaussian₁

lemma II_eq (n m : ℕ) (B : ℝ) :
    II n m B = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (ee j m : ℝ) * B ^ (n - j) := by
  have e : ∀ y : ℝ, He' (2 * m) y * (B + (y ^ 2 - 1)) ^ n =
      ∑ j ∈ range (n + 1), (B ^ (n - j) * (n.choose j : ℝ)) * (He' (2 * m) y * (y ^ 2 - 1) ^ j) := by
    intro y
    rw [add_comm B, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  unfold II
  simp_rw [e]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, int_Y_He]; ring
  · intro j _
    refine Integrable.const_mul ?_ _
    simpa only [zero_add] using intY (2 * m) j 0

lemma II_le (n m : ℕ) (B : ℝ) :
    |II n m B| ≤ ∑ j ∈ range (n + 1), (co n m j : ℝ) * |B| ^ (n - j) := by
  rw [II_eq]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_mul, abs_pow, co, ch_eq]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.abs_cast]

lemma co_zero_zero (n : ℕ) : co n 0 0 = 1 := by simp [co, ch, ee, gm]
lemma co_zero_one (n : ℕ) : co n 0 1 = 0 := by
  have : ee 1 0 = 0 := by decide
  simp [co, this]
lemma co_zero (n m : ℕ) (hm : 1 ≤ m) : co n m 0 = 0 := by
  have : (0 : ℕ).descFactorial (2 * m) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
  simp [co, ee, gm, this]

lemma He0 (x : ℝ) : He' 0 x = 1 := by simp [He']

lemma pow_le_II {p : ℕ} (hp : Even p) (B : ℝ) : B ^ p ≤ II p 0 B := by
  have hi : Integrable (fun y : ℝ => B + (y ^ 2 - 1)) gaussian₁ := by
    simpa only [He0, one_mul, pow_one] using intY 0 1 B
  have hi2 : Integrable ((fun x : ℝ => x ^ p) ∘ fun y : ℝ => B + (y ^ 2 - 1)) gaussian₁ := by
    simpa only [Function.comp_def, He0, one_mul] using intY 0 p B
  have h := (Even.convexOn_pow (𝕜 := ℝ) hp).map_integral_le (μ := gaussian₁)
    (continuous_pow p).continuousOn isClosed_univ (by simp) hi hi2
  have h1 : ∫ y, B + (y ^ 2 - 1) ∂gaussian₁ = B := by
    have := II_eq 1 0 B
    have e0 : ee 0 0 = 1 := by decide
    have e1 : ee 1 0 = 0 := by decide
    simpa [II, He0, sum_range_succ, e0, e1] using this
  rw [h1] at h
  simpa [II, He0] using h

end Mldsa.LawG.Num.Kap
