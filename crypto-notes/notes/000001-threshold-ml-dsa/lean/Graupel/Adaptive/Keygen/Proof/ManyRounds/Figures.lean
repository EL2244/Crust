import Graupel.Adaptive.Keygen.Statement.ManyRoundsCosts
import Graupel.Adaptive.Keygen.Proof.Rounds.Figures
/-! # Many key generations on real messages: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Real Finset Common Graupel.Proof.Two.Flood
open Graupel.Sizes (rejection_zero power_le)
open Figure (one price_le checks_le)
open Rounds (tosses)
set_option exponentiation.threshold 600

theorem few : one (2 ^ 84 + 16384 * 2 ^ 64) ≤ 2 ^ (-129.3 : ℝ) := by
  have a := Graupel.Sizes.least_le
  have e := two_le (x := -130.91) (-131) 9 100 1.0644 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n : calls (2 ^ 84 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ 1 / 2 ^ 159 ∧
      calls (2 ^ 84 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 ≤ 1 / 2 ^ 158 := by norm_num [calls]
  have n0 := Figure.calls_nonneg (2 ^ 84 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (calls (2 ^ 84 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
    power_le (a := -136.5) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a) (by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : bound (calls (2 ^ 84 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)) (2 ^ (-130.91 : ℝ)) (calls (2 ^ 84 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256) 0 0 ≤
      2 ^ (-131 : ℤ) * 1.0882 := by
    rw [bound, rejection_zero, zero_add]
    exact (add_le_add (add_le_add n.1 e) (u.trans d)).trans (by norm_num)
  have p := price_le (a := -130.37) (b := -130.15) (Figure.bound_nonneg n0 (by positivity))
    (((mul_le_mul_of_nonneg_left (add_le_add s le_rfl) (by norm_num)).trans (by norm_num)).trans
      (le_two (x := -130.37) (-131) 63 100 1.547 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  have r := two_le (x := -130.15) (-131) 17 20 1.803 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ((add_le_add (checks_le (by norm_num)) (p.trans r)).trans (by norm_num)).trans
    (le_two (x := -129.3) (-130) 7 10 1.624 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem many : one (2 ^ 128 + 16384 * 2 ^ 64) ≤ 2 ^ (-124.8 : ℝ) := by
  have a := Graupel.Sizes.least_le; have e := Sizes.error_le'
  have n : calls (2 ^ 128 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ 1.0001 / 2 ^ 127 ∧
      calls (2 ^ 128 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 ≤ 1.0001 / 2 ^ 126 := by norm_num [calls]
  have n0 := Figure.calls_nonneg (2 ^ 128 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)
  have b := le_two (x := -126 + 1 / 14) (-126) 1 14 1.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (calls (2 ^ 128 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤
      2 ^ (-126 + 1 / 9 : ℝ) :=
    power_le (a := -126 + 1 / 14) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a) (by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -126 + 1 / 9) (-126) 1 9 1.081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : bound (calls (2 ^ 128 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1)) (2 ^ (-130.91 : ℝ)) (calls (2 ^ 128 + 16384 * 2 ^ 64 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256) 0 0 ≤
      2 ^ (-126 : ℤ) * 1.6146 := by
    rw [bound, rejection_zero, zero_add]
    exact (add_le_add (add_le_add n.1 e) (u.trans d)).trans (by norm_num)
  have p := price_le (a := -125.04) (b := -124.83) (Figure.bound_nonneg n0 (by positivity))
    (((mul_le_mul_of_nonneg_left (add_le_add s le_rfl) (by norm_num)).trans (by norm_num)).trans
      (le_two (x := -125.04) (-126) 24 25 1.945 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  have r := two_le (x := -124.83) (-125) 17 100 1.1251 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ((add_le_add (checks_le (by norm_num)) (p.trans r)).trans (by norm_num)).trans
    (le_two (x := -124.8) (-125) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem guessed {q : ℕ} (l : q ≤ 2 ^ 180) : Keygen.Links.guesses (q + 128 * 2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 150 := by
  have q1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast l
  unfold Keygen.Links.guesses
  push_cast
  exact le_trans (by gcongr) (show 128 * (18446744073709551616 : ℝ) / 2 ^ 256 +
    3 * ((2 : ℝ) ^ 180 + 2361183241434822606848 + 256 * 18446744073709551616) ^ 2 / 2 ^ 512 ≤ _ by norm_num)
/-- The size is at most Q times that of one session with the engine's terms for one run. -/
theorem term_le {N Q qH q : ℕ} {y : ℝ} (hN : N ≤ 128) (l₀ : 1 ≤ Q) (l : Q ≤ 2 ^ 20) (lq : q ≤ 2 ^ 180) (u : one (qH + 16384 * 2 ^ 64) ≤ y) :
    size N N Q Q qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤
      Q * (N * (1 / 2 ^ 148 + 1 / 2 ^ 199 + 2 ^ (-131 : ℤ) * 1.2312 + 1.001 * (2 ^ (-135 : ℤ) + y))) := by
  have e : size N N Q Q qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) = N * (tosses q (2 ^ 64) + N / 2 ^ 294 + Moulin.Engine.soundnessError Q +
      Moulin.Engine.factor Q * (Q * (2 ^ (-135 : ℝ) + Keygen.Links.guesses (q + 128 * 2 ^ 64) (2 ^ 64) + one (qH + 16384 * 2 ^ 64)))) := by
    simp only [size, one, show qH + 16384 * 2 ^ 64 + 6 * 2 ^ 64 = qH + 16390 * 2 ^ 64 by ring, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show ∀ x : ℝ, (qH : ℝ) + 16384 * x + 6 * x = qH + 16390 * x from fun x => by ring]
    ring
  have a := two_le (x := -130.7) (-131) 3 10 1.2312 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ (-135 : ℝ) = 2 ^ (-135 : ℤ) := by rw [← rpow_intCast]; norm_num
  have N1 : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have Q1 : (1 : ℝ) ≤ Q := by exact_mod_cast l₀
  have c : (N : ℝ) / 2 ^ 294 ≤ 1 / 2 ^ 200 := (div_le_div_of_nonneg_right N1 (by positivity)).trans (by norm_num)
  have o0 : 0 ≤ one (qH + 16384 * 2 ^ 64) := add_nonneg (le_trans (by positivity) (Figure.checks_ge (by positivity)))
    (Figure.price_nonneg (Figure.bound_nonneg (Figure.calls_nonneg ..) (by positivity)))
  have g0 : 0 ≤ Keygen.Links.guesses (q + 128 * 2 ^ 64) (2 ^ 64) := by unfold Keygen.Links.guesses; positivity
  have last : Moulin.Engine.factor Q * (Q * (2 ^ (-135 : ℝ) + Keygen.Links.guesses (q + 128 * 2 ^ 64) (2 ^ 64) + one (qH + 16384 * 2 ^ 64))) ≤
      1.001 * (Q * (2 ^ (-135 : ℤ) + 1 / 2 ^ 150 + y)) := mul_le_mul (Net.factor_le l)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b.le (guessed lq)) u) (Q.cast_nonneg (α := ℝ))) (by positivity) (by norm_num)
  have first : tosses q (2 ^ 64) + N / 2 ^ 294 + 1 / 2 ^ 93000 ≤ Q * (1 / 2 ^ 149 + 1 / 2 ^ 199) :=
    (add_le_add (add_le_add (Rounds.guesses_le lq).1 c) Net.tiny).trans (le_trans (b := 1 / 2 ^ 149 + 1 / 2 ^ 199) (by norm_num)
      (le_mul_of_one_le_left (by positivity) Q1))
  have mid := mul_le_mul_of_nonneg_left a (Q.cast_nonneg (α := ℝ))
  have small : (Q : ℝ) * (1 / 2 ^ 149 + 1.001 * (1 / 2 ^ 150)) ≤ Q * (1 / 2 ^ 148) := mul_le_mul_of_nonneg_left (by norm_num) Q.cast_nonneg
  rw [e, mul_left_comm (Q : ℝ) N]
  refine mul_le_mul_of_nonneg_left ?_ N.cast_nonneg
  unfold Moulin.Engine.soundnessError
  generalize (1 : ℝ) / 2 ^ 93000 = z at first ⊢
  linarith
theorem times {T : ℕ} {k a b : ℝ} (hT : T ≤ 128) (t : (T : ℝ) ≤ 2 ^ k) (ha : a = k + -128.8) (hb : b = k + -124.7) :
    ∀ Q : ℕ, 1 ≤ Q → Q ≤ 2 ^ 20 → ∀ q ≤ 2 ^ 180, let s (qH : ℕ) := size T T Q Q qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ))
    s (2 ^ 84) ≤ Q * 2 ^ a ∧ s (2 ^ 128) ≤ Q * 2 ^ b := fun Q l₀ l q lq => by
  subst ha hb
  have f := few.trans (two_le (x := -129.3) (-130) 7 10 1.625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have m := many.trans (two_le (x := -124.8) (-125) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have x := le_two (x := -128.8) (-129) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y := le_two (x := -124.7) (-125) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have go {qH : ℕ} {u e : ℝ} (p : one (qH + 16384 * 2 ^ 64) ≤ u)
      (v : 1 / 2 ^ 148 + 1 / 2 ^ 199 + 2 ^ (-131 : ℤ) * 1.2312 + 1.001 * (2 ^ (-135 : ℤ) + u) ≤ (2 : ℝ) ^ e) :
      size T T Q Q qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ Q * 2 ^ (k + e) := by
    rw [rpow_add two_pos]
    exact (term_le hT l₀ l lq p).trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left v T.cast_nonneg).trans
      (mul_le_mul_of_nonneg_right t (by positivity))) Q.cast_nonneg)
  exact ⟨go f (le_trans (by norm_num) x), go m (le_trans (by norm_num) y)⟩
theorem figures : Figures := by
  simp only [Figures, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨times (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    times (k := 4.1) (by norm_num) ?_ (by norm_num) (by norm_num), times (k := 6.1) (by norm_num) ?_ (by norm_num) (by norm_num),
    times (k := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact le_trans (by norm_num) (le_two (x := 4.1) 4 1 10 1.0625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact le_trans (by norm_num) (le_two (x := 6.1) 6 1 10 1.046875 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
attribute [local irreducible] Moulin.Engine.After.trapdoorTerms Moulin.Engine.After.hidingTerms forger cell in
theorem reads : Reads := fun T N J loads E F c n Q A qH q M m ε hT zero => by
  let k := calls (qH + 16390 * M) (M + 1)
  refine (sum_congr rfl (g := fun _ => tosses q m + N / 2 ^ 294 + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (n * 2 ^ (-135 : ℝ) +
    Q * (Keygen.Links.guesses (q + 128 * M) M + Keygen.Whole.checks (qH + 16390 * M) + Keygen.Whole.price (bound k ε (k / 2 ^ 256) 0 0))))
    fun h _ => ?_).trans ?_
  · obtain ⟨u, v, rest⟩ := zero h
    rw [u, v, ← nsmul_eq_mul Q, ← card_range Q, ← sum_const, card_range]
    refine congrArg (_ + _ * ·) (congrArg (_ + ·) (sum_congr rfl fun g _ => ?_))
    obtain ⟨a, b, d, e, f⟩ := rest g
    simp only [Net.plain, After.limit, a, b, d, e, f, mul_zero, zero_add, k]
  · rw [sum_const, Fin.card_filter_val_lt, min_eq_right hT, nsmul_eq_mul, size]
end Graupel.Adaptive.Keygen.ManyRounds
