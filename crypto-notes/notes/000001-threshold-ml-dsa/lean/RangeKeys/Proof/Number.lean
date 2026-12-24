import RangeKeys.Statement.Number
import RangeKeys.Main
import Common.Tools.ChallengeLaw
/-! The two quantum bounds at two prices, and the search among the challenges beside them. -/
noncomputable section
namespace RangeKeys.Hashed.Plain
open Common ShortLived RangeKeys.Lists Classical Finset Function
set_option exponentiation.threshold 600

theorem printed_small {t d : ℝ} {N : ℕ} (t0 : 0 ≤ t) (d0 : 0 ≤ d) (ht : t ≤ 2 ^ 98) (hd : d ≤ 2 ^ 98) (hN : N ≤ 128) :
    t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ N / 2 ^ 506 + t ^ 3 / 2 ^ 508 ≤ 1 / 2 ^ 83 :=
  le_trans (b := (2 ^ 98) ^ 3 / 2 ^ 502 + (2 ^ 98 + 1) * 2 ^ 98 / 2 ^ 377 + 1 / 2 ^ 149 + (2 ^ 98) ^ 3 * 2 ^ 128 / 2 ^ 506 +
    (2 ^ 98) ^ 3 / 2 ^ 508) (by gcongr; exact one_le_two) (by norm_num)

theorem sum_range_le {u : ℕ} {f : ℕ → ℝ} {x : ℝ} (h : ∀ j < u, f j ≤ x) : ∑ j ∈ range u, f j ≤ u * x := by
  simpa using sum_le_card_nsmul (range u) f x fun j hj => h j (mem_range.1 hj)

theorem priced : Priced := by
  intro G w s row hrow size most repeats pre hm B X 𝒜 k d h n m t σ ε caps asks dk calls ht ℬ W one all ε0 euf msis
  obtain ⟨a, b⟩ := Main.plainAtRowsQuantum G w s row hrow size most repeats pre hm 𝒜 k d h n m t caps asks dk (ht.trans (by norm_num))
  have t' : (t : ℝ) ≤ 2 ^ 98 := by exact_mod_cast ht
  have d' : (d : ℝ) ≤ 2 ^ 98 := by exact_mod_cast (by omega : d ≤ 2 ^ 98)
  have small := printed_small (Nat.cast_nonneg t) (Nat.cast_nonneg d) t' d' s.size.2
  have f : forged ℬ ≤ size * σ := by
    refine (sum_le_card_nsmul univ _ σ fun j _ => euf j).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  refine ⟨fun l => ?_, fun l one' => ?_⟩
  · have e : s.each ℬ W ≤ most * (ε + σ) := sum_range_le fun j hj => add_le_add (max_le ε0 (l j hj).1) (l j hj).2
    have c : (t : ℝ) ^ 3 / 2 ^ 503 ≤ t ^ 3 / 2 ^ 502 := by gcongr <;> norm_num
    have c' : (1 : ℝ) / 2 ^ 269 ≤ 1 / 2 ^ 149 := by norm_num
    have := a ((Nat.le_add_right _ _).trans calls)
    linarith
  · have e : s.once ℬ W ≤ most * ε + σ := add_le_add (sum_range_le fun j hj => max_le ε0 (l j hj)) one'
    have := b calls
    linarith

theorem searched : Searched := by
  have n : 127 * 2 ^ 225 ≤ 100 * #Ball ∧ 100 * #Ball ≤ 128 * 2 ^ 225 := by
    rw [card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have lo : (127 * 2 ^ 225 : ℝ) ≤ 100 * #Ball := by exact_mod_cast n.1
  have hi : (100 * #Ball : ℝ) ≤ 128 * 2 ^ 225 := by exact_mod_cast n.2
  have p : (0 : ℝ) < #Ball := by linarith [show (0 : ℝ) < 127 * 2 ^ 225 by positivity]
  have p4 : (0 : ℝ) < 4 * #Ball := mul_pos four_pos p
  simp only [Searched, ← mul_div_assoc, lt_div_iff₀ p4, div_lt_iff₀ p]
  refine ⟨⟨by linarith, by linarith, fun G size most pre n m a b c d e f => ?_⟩, ⟨by linarith, by norm_num⟩, ⟨by linarith, by norm_num⟩,
    by linarith, by norm_num⟩
  have := Main.plainMet.2.2 G size most pre n m a b c e f
  omega
end RangeKeys.Hashed.Plain
