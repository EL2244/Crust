import Pingo.Masks.Statement.Piece
/-! # The binomial masses and the constant `J` -/
noncomputable section
namespace Pingo.Masks.Proof
open Finset Real

theorem binom_pos {β : ℕ} (h : β ≤ 32) : 0 < binom β := by
  have := Nat.choose_pos h
  unfold binom; positivity
theorem binom_nonneg (β : ℕ) : 0 ≤ binom β := by unfold binom; positivity
theorem binom_step {β : ℕ} (h : β ≤ 32) : binom (β + 1) * (β + 1) = binom β * (32 - β) := by
  have := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq 32 β)
  push_cast [h] at this
  unfold binom
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, this]

/-- The first eight terms of the series of `artanh`. -/
def ser (u : ℚ) : ℚ := ∑ i ∈ range 8, u ^ (2 * i + 1) / (2 * i + 1)
/-- The argument at `β`. -/
def arg (β : ℕ) : ℚ := |31 - 2 * (β : ℚ)| / 33
/-- The mass `P_β`, in a form that computes. -/
def mass (β : ℕ) : ℚ := ((32 : ℕ).descFactorial β / β.factorial : ℕ) / 2 ^ 32

theorem mass_eq (β : ℕ) : (mass β : ℝ) = binom β := by
  rw [mass, binom, Nat.choose_eq_descFactorial_div_factorial]; push_cast [-Nat.cast_div]; rfl

theorem term_eq {β : ℕ} (h : β < 32) : (binom (β + 1) - binom β) * log (binom (β + 1) / binom β) =
    |binom (β + 1) - binom β| * log ((1 + arg β) / (1 - arg β)) := by
  have p0 := binom_pos h.le
  have s := binom_step h.le
  have b0 : (0 : ℝ) ≤ β := β.cast_nonneg
  have b1 : (β : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ h
  have r : binom (β + 1) / binom β = (32 - β) / (β + 1) := by
    rw [div_eq_div_iff p0.ne' (by positivity), s, mul_comm]
  have d : (binom (β + 1) - binom β) * (β + 1) = binom β * (31 - 2 * β) := by linarith
  rw [r, arg]
  push_cast
  rcases le_total (0 : ℝ) (31 - 2 * β) with c | c
  · rw [abs_of_nonneg c, abs_of_nonneg (by nlinarith [mul_nonneg p0.le c])]
    congr 2
    rw [div_eq_div_iff (by positivity) (by linarith)]; ring
  · rw [abs_of_nonpos c, abs_of_nonpos (by nlinarith [mul_nonneg p0.le (neg_nonneg.2 c)]), neg_mul, ← mul_neg, ← log_inv,
      inv_div]
    congr 2
    rw [div_eq_div_iff (by positivity) (by linarith)]; ring

theorem arg_mem {β : ℕ} (h : β < 32) : (0 : ℝ) ≤ arg β ∧ (arg β : ℝ) < 1 := by
  have b0 : (0 : ℝ) ≤ β := β.cast_nonneg
  have b1 : (β : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ h
  rw [arg]; push_cast
  exact ⟨by positivity, by rw [div_lt_one (by norm_num), abs_lt]; constructor <;> linarith⟩

theorem lower_sum : 1 / 7.9885 < ∑ β ∈ range 32, |mass (β + 1) - mass β| * (2 * ser (arg β)) := by decide +kernel
theorem upper_sum : ∑ β ∈ range 32, |mass (β + 1) - mass β| * (2 * (ser (arg β) + arg β ^ 17 / (1 - arg β ^ 2))) < 1 / 7.988 := by
  decide +kernel

theorem jValue : JValue := by
  have lo := (Rat.cast_lt (K := ℝ)).2 lower_sum
  have hi := (Rat.cast_lt (K := ℝ)).2 upper_sum
  simp only [ser] at lo hi
  push_cast [mass_eq] at lo hi
  refine ⟨lt_of_lt_of_le (by norm_num at lo ⊢; exact lo) (sum_le_sum fun β hβ => ?_),
    lt_of_le_of_lt (sum_le_sum fun β hβ => ?_) (by norm_num at hi ⊢; exact hi)⟩
  all_goals
    have h := mem_range.1 hβ
    rw [term_eq h]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  · linarith [sum_range_le_log_div (arg_mem h).1 (arg_mem h).2 8]
  · linarith [log_div_le_sum_range_add (arg_mem h).1 (arg_mem h).2 8]

theorem eighth_lt : 1 / 8 < J := lt_trans (by norm_num) jValue.1

end Pingo.Masks.Proof
