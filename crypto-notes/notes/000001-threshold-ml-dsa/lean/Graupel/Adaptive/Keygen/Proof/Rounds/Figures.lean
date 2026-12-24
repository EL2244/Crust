import Graupel.Adaptive.Keygen.Statement.RoundsCosts
import Graupel.Adaptive.Keygen.Proof.Net.Figures
/-! # All rounds on real messages: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Real Finset Common Graupel.Proof.Two.Flood
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Links (guesses)
open Figure (one)
set_option exponentiation.threshold 600

theorem guesses_le {q : ℕ} (l : q ≤ 2 ^ 180) : tosses q (2 ^ 64) ≤ 1 / 2 ^ 149 ∧ guesses q (2 ^ 64) ≤ 1 / 2 ^ 150 := by
  have q1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast l
  unfold tosses guesses
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨le_trans (by gcongr) (show 6 * ((2 : ℝ) ^ 180 + 390 * 2 ^ 64) ^ 2 / 2 ^ 512 ≤ _ by norm_num), le_trans (by gcongr)
    (show 128 * (2 : ℝ) ^ 64 / 2 ^ 256 + 3 * ((2 : ℝ) ^ 180 + 256 * 2 ^ 64) ^ 2 / 2 ^ 512 ≤ _ by norm_num)⟩
/-- The size is that of the game on ideal channels and two small terms. -/
theorem term_le {N n qH q : ℕ} {y : ℝ} (hN : N ≤ 128) (l : n ≤ 2 ^ 20) (lq : q ≤ 2 ^ 180) (u : one qH ≤ y) :
    size N N n qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤
      N * (1 / 2 ^ 148 + 1 / 2 ^ 199 + n * (2 ^ (-131 : ℤ) * 1.2312) + 1.001 * (n * 2 ^ (-135 : ℤ) + y)) := by
  have e : size N N n qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) = Net.size N N n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) +
      N * (tosses q (2 ^ 64) + Moulin.Engine.factor n * guesses q (2 ^ 64)) := by unfold size Net.size; ring
  have g0 : 0 ≤ guesses q (2 ^ 64) := by unfold guesses; positivity
  have a := mul_le_mul (Net.factor_le l) (guesses_le lq).2 g0 (by norm_num)
  have b : tosses q (2 ^ 64) + Moulin.Engine.factor n * guesses q (2 ^ 64) ≤ 1 / 2 ^ 148 :=
    (add_le_add (guesses_le lq).1 a).trans (by norm_num)
  rw [e]
  linarith [Net.term_le hN l u, mul_le_mul_of_nonneg_left b (N.cast_nonneg (α := ℝ))]
theorem times {T : ℕ} {k a b d : ℝ} (hT : T ≤ 128) (t : (T : ℝ) ≤ 2 ^ k) (ha : a = k + -128.8) (hb : b = k + -124.7) (hd : d = k + -110.6) :
    ∀ q ≤ 2 ^ 180, let s (n qH : ℕ) := size T T n qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ))
    s 1 (2 ^ 84) ≤ 2 ^ a ∧ s 1 (2 ^ 128) ≤ 2 ^ b ∧ s (2 ^ 20) (2 ^ 84) ≤ 2 ^ d ∧ s (2 ^ 20) (2 ^ 128) ≤ 2 ^ d := fun q lq => by
  subst ha hb hd
  have f := Figure.few.trans (two_le (x := -129.3) (-130) 7 10 1.625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have m := Figure.many.trans (two_le (x := -124.8) (-125) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have x := le_two (x := -128.8) (-129) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y := le_two (x := -124.7) (-125) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z := le_two (x := -110.6) (-111) 2 5 1.319 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have go {n qH : ℕ} {u e : ℝ} (l : n ≤ 2 ^ 20) (p : one qH ≤ u)
      (v : 1 / 2 ^ 148 + 1 / 2 ^ 199 + n * (2 ^ (-131 : ℤ) * 1.2312) + 1.001 * (n * 2 ^ (-135 : ℤ) + u) ≤ (2 : ℝ) ^ e) :
      size T T n qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ 2 ^ (k + e) := by
    rw [rpow_add two_pos]
    exact (term_le hT l lq p).trans ((mul_le_mul_of_nonneg_left v T.cast_nonneg).trans (mul_le_mul_of_nonneg_right t (by positivity)))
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
attribute [local irreducible] Moulin.Engine.After.trapdoorTerms Moulin.Engine.After.hidingTerms forger cell in
theorem reads : Reads := fun T N J loads E F c n A qH q M m ε hT zero => by
  let k := calls (qH + 6 * M) (M + 1)
  refine (sum_congr rfl (g := fun _ => tosses q m + N / 2 ^ 294 + soundnessError n + Moulin.Engine.factor n * (n * 2 ^ (-135 : ℝ) +
    guesses q M + Keygen.Whole.checks (qH + 6 * M) + Keygen.Whole.price (bound k ε (k / 2 ^ 256) 0 0))) fun h _ => ?_).trans ?_
  · obtain ⟨u, v, a, b, d, e, f⟩ := zero h
    rw [u, v]
    simp only [Net.plain, After.limit, a, b, d, e, f, mul_zero, zero_add, k]
  · rw [sum_const, Fin.card_filter_val_lt, min_eq_right hT, nsmul_eq_mul, size]
theorem figures : Figures := ⟨reads, small⟩
end Graupel.Adaptive.Keygen.Rounds
