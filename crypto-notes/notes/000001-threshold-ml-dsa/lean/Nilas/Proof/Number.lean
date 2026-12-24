import Nilas.Statement.Number
import Nilas.Main
import Nilas.Witness.Counted
import Common.Tools.ChallengeLaw
/-! The bound with one price, and the price of a search among the challenges. -/
noncomputable section
namespace Nilas
open Common ShortLived Finset Real
set_option exponentiation.threshold 600

theorem priced : Priced := fun w hw T L n q d h qS U m N δ 𝒜 caps moves own dq UN N128 hδ e s l => by
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have base := atRowsQuantum w hw T L n q d h qS U m N 𝒜 caps moves own dq UN (N128.trans (by norm_num))
  obtain ⟨a, b⟩ := Witness.termsRead w T L n U m 𝒜.shadow δ δ0
  have N' : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast N128
  have d' : (d : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : d ≤ 2 ^ 128)
  have U0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have c : (N : ℝ) ^ 3 / 2 ^ 506 ≤ δ := le_trans (b := (2 ^ 128) ^ 3 / 2 ^ 506) (by gcongr) (le_trans (by norm_num) hδ)
  have t : (U : ℝ) * (d + 1) * N / 2 ^ 359 ≤ U * (0.008 * δ) := by
    rw [mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (b := (2 ^ 128 + 1) * 2 ^ 128 / 2 ^ 359) (by gcongr) ?_) U0
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hδ (by norm_num))
  nlinarith [a e s, b l]

theorem ball_between : 127 / 100 * 2 ^ 225 ≤ (#Ball : ℝ) ∧ (#Ball : ℝ) ≤ 128 / 100 * 2 ^ 225 := by
  have : 127 * 2 ^ 225 ≤ 100 * #Ball ∧ 100 * #Ball ≤ 128 * 2 ^ 225 := by
    rw [card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have a : (127 * 2 ^ 225 : ℝ) ≤ 100 * #Ball := by exact_mod_cast this.1
  have b : (100 * #Ball : ℝ) ≤ 128 * 2 ^ 225 := by exact_mod_cast this.2
  exact ⟨by linarith, by linarith⟩

theorem searched : Searched := by
  obtain ⟨lo, hi⟩ := ball_between
  have p : (0 : ℝ) < #Ball := lt_of_lt_of_le (by norm_num) lo
  refine ⟨fun q d h n dq hh hn => ?_, by norm_num, ?_⟩
  · have dq' : ((2 : ℕ) : ℝ) * d * q ≤ 2 ^ 161 := by exact_mod_cast (by rw [mul_assoc]; omega : 2 * d * q ≤ 2 ^ 161)
    have h' : (n : ℝ) + (2 : ℕ) * h ≤ 2 ^ 130 := by exact_mod_cast (by omega : n + 2 * h ≤ 2 ^ 130)
    have μ : (1 : ℝ) / #Ball ≤ 1 / (127 / 100 * 2 ^ 225) := one_div_le_one_div_of_le (by norm_num) lo
    have a : √(((n : ℝ) + (2 : ℕ) * h) * (1 / #Ball)) ≤ 1 / 2 ^ 47 :=
      sqrt_le_iff.2 ⟨by positivity, (mul_le_mul h' μ (one_div_pos.2 p).le (by positivity)).trans (by norm_num)⟩
    have b : √(((2 : ℕ) : ℝ) * d * q * (1 / #Ball)) ≤ 89 / 100 / 2 ^ 32 :=
      sqrt_le_iff.2 ⟨by positivity, (mul_le_mul dq' μ (one_div_pos.2 p).le (by positivity)).trans (by norm_num)⟩
    exact (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (mul_nonneg zero_le_two (sqrt_nonneg _)))
      (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans (by norm_num)
  · have p4 : (0 : ℝ) < 4 * #Ball := mul_pos four_pos p
    simp only [← mul_div_assoc, lt_div_iff₀ p4, div_lt_iff₀ p4]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
end Nilas
