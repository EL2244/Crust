import Graupel.Adaptive.Keygen.Statement.NetCosts
import Graupel.Adaptive.Keygen.Proof.Figures
/-! # Key generation on the lattice engine under adaptive corruption: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Real Finset Common Graupel.Proof.Two.Flood
open Moulin.Engine (soundnessError)
open Figure (one)

theorem factor_le {n : ℕ} (l : n ≤ 2 ^ 20) : Moulin.Engine.factor n ≤ 1.001 := by
  have a : (2 : ℝ) ^ (-75.77 : ℝ) ≤ 2 ^ (-75 : ℤ) := by
    rw [← rpow_intCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have n1 : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast l
  have b : n * (2 : ℝ) ^ (-75.77 : ℝ) ≤ 0.0001 := (mul_le_mul n1 a (by positivity) (by norm_num)).trans (by norm_num)
  have c := (abs_le.1 (abs_exp_sub_one_le (x := (0.0001 : ℝ)) (by norm_num [abs_of_pos]))).2
  rw [abs_of_pos (by norm_num)] at c
  exact (exp_le_exp.2 b).trans (by linarith)
theorem tiny : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
set_option exponentiation.threshold 300 in
/-- The term of one uploader, from a bound y on the term over the ideal engine. -/
theorem term_le {N n qH : ℕ} {y : ℝ} (hN : N ≤ 128) (l : n ≤ 2 ^ 20) (u : one qH ≤ y) :
    size N N n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤
      N * (1 / 2 ^ 199 + n * (2 ^ (-131 : ℤ) * 1.2312) + 1.001 * (n * 2 ^ (-135 : ℤ) + y)) := by
  have a := two_le (x := -130.7) (-131) 3 10 1.2312 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ (-135 : ℝ) = 2 ^ (-135 : ℤ) := by rw [← rpow_intCast]; norm_num
  have N1 : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have c : (N : ℝ) / 2 ^ 294 ≤ 1 / 2 ^ 200 := (div_le_div_of_nonneg_right N1 (by positivity)).trans (by
    rw [show (2 : ℝ) ^ 294 = 2 ^ 94 * 2 ^ 200 by rw [← pow_add], ← div_div]; gcongr; norm_num)
  have o0 : 0 ≤ one qH := add_nonneg (le_trans (by positivity) (Figure.checks_ge (by positivity)))
    (Figure.price_nonneg (Figure.bound_nonneg (Figure.calls_nonneg ..) (by positivity)))
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) N.cast_nonneg
  · have := mul_le_mul_of_nonneg_left a n.cast_nonneg
    have e : (1 : ℝ) / 2 ^ 199 = 1 / 2 ^ 200 + 1 / 2 ^ 200 := by norm_num
    unfold soundnessError
    linarith [tiny]
  · rw [add_assoc, b]
    exact mul_le_mul (factor_le l) (add_le_add le_rfl u) (add_nonneg (by positivity) o0) (by norm_num)
theorem times {T : ℕ} {k a b d : ℝ} (hT : T ≤ 128) (t : (T : ℝ) ≤ 2 ^ k) (ha : a = k + -128.8) (hb : b = k + -124.7) (hd : d = k + -110.6) :
    let s (n qH : ℕ) := size T T n qH (2 ^ 64) (2 ^ (-130.91 : ℝ))
    s 1 (2 ^ 84) ≤ 2 ^ a ∧ s 1 (2 ^ 128) ≤ 2 ^ b ∧ s (2 ^ 20) (2 ^ 84) ≤ 2 ^ d ∧ s (2 ^ 20) (2 ^ 128) ≤ 2 ^ d := by
  subst ha hb hd
  have f := Figure.few.trans (two_le (x := -129.3) (-130) 7 10 1.625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have m := Figure.many.trans (two_le (x := -124.8) (-125) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have x := le_two (x := -128.8) (-129) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y := le_two (x := -124.7) (-125) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z := le_two (x := -110.6) (-111) 2 5 1.319 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have go {n qH : ℕ} {u e : ℝ} (l : n ≤ 2 ^ 20) (p : one qH ≤ u)
      (q : 1 / 2 ^ 199 + n * (2 ^ (-131 : ℤ) * 1.2312) + 1.001 * (n * 2 ^ (-135 : ℤ) + u) ≤ (2 : ℝ) ^ e) :
      size T T n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ 2 ^ (k + e) := by
    rw [rpow_add two_pos]
    exact (term_le hT l p).trans ((mul_le_mul_of_nonneg_left q T.cast_nonneg).trans (mul_le_mul_of_nonneg_right t (by positivity)))
  exact ⟨go (by norm_num) f (le_trans (by norm_num) x), go (by norm_num) m (le_trans (by norm_num) y),
    go le_rfl f (le_trans (by norm_num) z), go le_rfl m (le_trans (by norm_num) z)⟩
theorem small : Small := by
  simp only [Small, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨times (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    times (k := 4.1) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num),
    times (k := 6.1) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num),
    times (k := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact le_trans (by norm_num) (le_two (x := 4.1) 4 1 10 1.0625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact le_trans (by norm_num) (le_two (x := 6.1) 6 1 10 1.046875 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
attribute [local irreducible] Moulin.Engine.After.trapdoorTerms Moulin.Engine.After.hidingTerms soloist cell in
theorem reads : Reads := fun T N loads D E F c n A qH M ε hT zero => by
  let m := calls (qH + 6 * M) (M + 1)
  refine (sum_congr rfl (g := fun _ => N / 2 ^ 294 + soundnessError n + Moulin.Engine.factor n * (n * 2 ^ (-135 : ℝ) +
    Keygen.Whole.checks (qH + 6 * M) + Keygen.Whole.price (bound m ε (m / 2 ^ 256) 0 0))) fun h _ => ?_).trans ?_
  · obtain ⟨u, v, a, b, d, e, f⟩ := zero h
    rw [u, v]
    simp only [plain, After.limit, a, b, d, e, f, mul_zero, zero_add, m]
  · rw [sum_const, Fin.card_filter_val_lt, min_eq_right hT, nsmul_eq_mul, size]
theorem figures : Figures := ⟨reads, small⟩
end Graupel.Adaptive.Keygen.Net
