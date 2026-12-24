import LowerBounds.Common.Average
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Tails of a count over a uniform table

Each row of a uniform table `G : A → S` meets an event `E` on its own, so the number of rows that meet it is a sum of
independent indicators. Its exponential moment is a product, and Markov's inequality gives Chernoff's tails. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Real LowerBounds.Oracle

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [Nonempty S]

/-- The number of rows of `G` whose value meets `E`. -/
def hits (E : S → Prop) (G : A → S) : ℕ := #{a | E (G a)}

omit [DecidableEq A] [Fintype S] [Nonempty S] in
theorem hits_eq (E : S → Prop) (G : A → S) : (hits E G : ℝ) = ∑ a, ind (E (G a)) := by
  rw [hits, card_filter]; push_cast; rfl

omit [DecidableEq A] [Fintype S] [Nonempty S] in
theorem exp_hits (E : S → Prop) (s : ℝ) (G : A → S) : exp (s * hits E G) = ∏ a, exp (s * ind (E (G a))) := by
  rw [hits_eq, mul_sum, exp_sum]

theorem exp_ind (p : Prop) (s : ℝ) : exp (s * ind p) = 1 + ind p * (exp s - 1) := by
  unfold ind; split_ifs <;> simp

/-- The exponential moment of the count is a power. -/
theorem avg_exp_hits (E : S → Prop) (s : ℝ) :
    avg (fun G : A → S => exp (s * hits E G)) = (1 + pr E * (exp s - 1)) ^ Fintype.card A := by
  simp_rw [exp_hits]
  rw [avg_pi_prod (fun _ o => exp (s * ind (E o))), prod_const, card_univ]
  congr 1
  simp_rw [exp_ind, avg_add, avg_const, avg_mul_right, ← pr_eq]

/-- **The upper tail.** For `s ≥ 0`, at least `t` rows meet `E` with chance at most $(1 + p (e^s - 1))^{|A|} e^{-st}$. -/
theorem upper_tail (E : S → Prop) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    pr (fun G : A → S => t ≤ hits E G) ≤ (1 + pr E * (exp s - 1)) ^ Fintype.card A / exp (s * t) := by
  rw [pr_eq, ← avg_exp_hits, div_eq_mul_inv, ← avg_mul_right]
  refine avg_mono fun G => ?_
  unfold ind; split_ifs with h
  · rw [← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left h hs)
  · positivity

/-- **The lower tail.** For `s ≥ 0`, at most `t` rows meet `E` with chance at most $(1 + p (e^{-s} - 1))^{|A|} e^{st}$. -/
theorem lower_tail (E : S → Prop) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    pr (fun G : A → S => (hits E G : ℝ) ≤ t) ≤ (1 + pr E * (exp (-s) - 1)) ^ Fintype.card A * exp (s * t) := by
  rw [pr_eq, ← avg_exp_hits, ← avg_mul_right]
  refine avg_mono fun G => ?_
  unfold ind; split_ifs with h
  · rw [← exp_add]; exact one_le_exp (by nlinarith)
  · positivity

/-- A power of `1 + x` is at most the exponential of the sum. -/
theorem pow_le_exp {x : ℝ} (h : 0 ≤ 1 + x) (N : ℕ) : (1 + x) ^ N ≤ exp (N * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ h (by linarith [add_one_le_exp x]) N

/-- The exponential of a large negative number is below a power of a half. -/
theorem exp_neg_le {x : ℝ} (k : ℕ) (h : (k : ℝ) ≤ x) : exp (-x) ≤ 1 / 2 ^ k := by
  rw [exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ k ≤ exp 1 ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) k
    _ = exp (k * 1) := (exp_nat_mul 1 k).symm
    _ ≤ exp x := exp_le_exp.2 (by linarith)

end LowerBounds.Rounds
