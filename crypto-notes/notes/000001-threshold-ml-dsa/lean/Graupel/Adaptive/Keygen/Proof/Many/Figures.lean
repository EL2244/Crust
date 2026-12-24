import Graupel.Adaptive.Keygen.Statement.Many
import Graupel.Adaptive.Keygen.Proof.Net.Figures
/-! # Many key generations: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Real Finset Common Graupel.Proof.Two.Flood
open Graupel.Sizes (rejection_zero power_le)
open Figure (one price_le checks_le)

set_option exponentiation.threshold 300 in
theorem size_eq (T N n qH M : ℕ) (ε : ℝ) : size T N n qH M ε = n * Net.size T N 1 (qH + 16381 * M) M ε := by
  simp only [size, Net.size, show qH + 16381 * M + 6 * M = qH + 16387 * M by ring, Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, show (qH : ℝ) + 16381 * M + 6 * M = qH + 16387 * M by ring]
  ring
theorem few : one (2 ^ 84 + 16381 * 2 ^ 64) ≤ 2 ^ (-129.3 : ℝ) := by
  have a := Graupel.Sizes.least_le
  have e := two_le (x := -130.91) (-131) 9 100 1.0644 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n : calls (2 ^ 84 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ 1 / 2 ^ 159 ∧
      calls (2 ^ 84 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 ≤ 1 / 2 ^ 158 := by norm_num [calls]
  have n0 := Figure.calls_nonneg (2 ^ 84 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (calls (2 ^ 84 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
    power_le (a := -136.5) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a) (by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : bound (calls (2 ^ 84 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)) (2 ^ (-130.91 : ℝ)) (calls (2 ^ 84 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256) 0 0 ≤
      2 ^ (-131 : ℤ) * 1.0882 := by
    rw [bound, rejection_zero, zero_add]
    exact (add_le_add (add_le_add n.1 e) (u.trans d)).trans (by norm_num)
  have p := price_le (a := -130.37) (b := -130.15) (Figure.bound_nonneg n0 (by positivity))
    (((mul_le_mul_of_nonneg_left (add_le_add s le_rfl) (by norm_num)).trans (by norm_num)).trans
      (le_two (x := -130.37) (-131) 63 100 1.547 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  have r := two_le (x := -130.15) (-131) 17 20 1.803 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ((add_le_add (checks_le (by norm_num)) (p.trans r)).trans (by norm_num)).trans
    (le_two (x := -129.3) (-130) 7 10 1.624 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem many : one (2 ^ 128 + 16381 * 2 ^ 64) ≤ 2 ^ (-124.8 : ℝ) := by
  have a := Graupel.Sizes.least_le; have e := Sizes.error_le'
  have n : calls (2 ^ 128 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ 1.0001 / 2 ^ 127 ∧
      calls (2 ^ 128 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 ≤ 1.0001 / 2 ^ 126 := by norm_num [calls]
  have n0 := Figure.calls_nonneg (2 ^ 128 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)
  have b := le_two (x := -126 + 1 / 14) (-126) 1 14 1.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (calls (2 ^ 128 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤
      2 ^ (-126 + 1 / 9 : ℝ) :=
    power_le (a := -126 + 1 / 14) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a) (by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -126 + 1 / 9) (-126) 1 9 1.081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : bound (calls (2 ^ 128 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)) (2 ^ (-130.91 : ℝ)) (calls (2 ^ 128 + 16381 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256) 0 0 ≤
      2 ^ (-126 : ℤ) * 1.6146 := by
    rw [bound, rejection_zero, zero_add]
    exact (add_le_add (add_le_add n.1 e) (u.trans d)).trans (by norm_num)
  have p := price_le (a := -125.04) (b := -124.83) (Figure.bound_nonneg n0 (by positivity))
    (((mul_le_mul_of_nonneg_left (add_le_add s le_rfl) (by norm_num)).trans (by norm_num)).trans
      (le_two (x := -125.04) (-126) 24 25 1.945 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  have r := two_le (x := -124.83) (-125) 17 100 1.1251 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ((add_le_add (checks_le (by norm_num)) (p.trans r)).trans (by norm_num)).trans
    (le_two (x := -124.8) (-125) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem times {T : ℕ} {k a b : ℝ} (hT : T ≤ 128) (t : (T : ℝ) ≤ 2 ^ k) (ha : a = k + -128.8) (hb : b = k + -124.7) (n : ℕ) :
    let s (qH : ℕ) := size T T n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)); s (2 ^ 84) ≤ n * 2 ^ a ∧ s (2 ^ 128) ≤ n * 2 ^ b := by
  subst ha hb
  have f := few.trans (two_le (x := -129.3) (-130) 7 10 1.625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have m := many.trans (two_le (x := -124.8) (-125) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have x := le_two (x := -128.8) (-129) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y := le_two (x := -124.7) (-125) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have go {qH : ℕ} {u e : ℝ} (p : one (qH + 16381 * 2 ^ 64) ≤ u)
      (q : 1 / 2 ^ 199 + (1 : ℕ) * (2 ^ (-131 : ℤ) * 1.2312) + 1.001 * ((1 : ℕ) * 2 ^ (-135 : ℤ) + u) ≤ (2 : ℝ) ^ e) :
      size T T n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ n * 2 ^ (k + e) := by
    rw [size_eq, rpow_add two_pos]
    exact mul_le_mul_of_nonneg_left ((Net.term_le hT (by norm_num) p).trans ((mul_le_mul_of_nonneg_left q T.cast_nonneg).trans
      (mul_le_mul_of_nonneg_right t (by positivity)))) n.cast_nonneg
  exact ⟨go f (le_trans (by norm_num) x), go m (le_trans (by norm_num) y)⟩
theorem small : Small := by
  simp only [Small, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨times (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    times (k := 4.1) (by norm_num) ?_ (by norm_num) (by norm_num), times (k := 6.1) (by norm_num) ?_ (by norm_num) (by norm_num),
    times (k := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact le_trans (by norm_num) (le_two (x := 4.1) 4 1 10 1.0625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact le_trans (by norm_num) (le_two (x := 6.1) 6 1 10 1.046875 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
attribute [local irreducible] Moulin.Engine.After.trapdoorTerms Moulin.Engine.After.hidingTerms soloist cell in
theorem reads : Reads := fun T N loads D E F c n A qH M ε hT zero => by
  let k := calls (qH + 16387 * M) (M + 1)
  refine (sum_congr rfl (g := fun _ => n * (N / 2 ^ 294 + Moulin.Engine.soundnessError 1 + Moulin.Engine.factor 1 * (2 ^ (-135 : ℝ) +
    Keygen.Whole.checks (qH + 16387 * M) + Keygen.Whole.price (bound k ε (k / 2 ^ 256) 0 0)))) fun h _ => ?_).trans ?_
  · refine (sum_congr rfl fun m _ => ?_).trans ((sum_const _).trans (by rw [card_range, nsmul_eq_mul]))
    obtain ⟨u, v, a, b, d, e, f⟩ := zero h m
    rw [u, v]
    simp only [Net.plain, After.limit, a, b, d, e, f, mul_zero, zero_add, k]
  · rw [sum_const, Fin.card_filter_val_lt, min_eq_right hT, nsmul_eq_mul, size, mul_assoc]
theorem figures : Figures := ⟨reads, small⟩
end Graupel.Adaptive.Keygen.Many
