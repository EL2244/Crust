import LowerBounds.Copies.Wide.Main
import LowerBounds.Copies.Witness.Clones
import LowerBounds.Copies.Witness.Counter
/-! # Wide keys under counters and clones -/
namespace LowerBounds.Copies.Wide.Witness
open Common LowerBounds.Leak
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball
variable (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ))

/-- **Witness.** Clones of one backup lose a block of size at most 1,024 once `M (X - k)` reaches `2^28`, for nonce
pieces of root mean square at most 6,000 and size at most 48,000, uniform challenges and no rejection test. -/
theorem clones (M X k : ℕ) [NeZero M] (hs : size s ≤ 1024) (hd : Draws d (6000 ^ 2) 48000) (h : 2 ^ 28 ≤ M * (X - k)) :
    15 / 16 ≤ (Clones.key M X k s d Witness.uniform).win (Clones.apart M) (fun _ _ _ => true) (M * X) (average 49) (2 ^ 28) := by
  simpa only [Clones.lone_sure, Finset.sum_const_zero, add_zero] using share _ _ _ _ _ _ _ (M * X)
    (Clones.key M X k s d Witness.uniform) (Clones.apart M) (fun _ _ _ => true) false (fun _ => X - k)
    (Clones.short M X k s d _ hs hd) Witness.uniform_fair Witness.uniform_ball (by simpa using h)

/-- **Witness.** Nine processes that each stop at a ninth of `2^28` lose such a block, on such pieces and challenges. -/
theorem counters (hs : size s ≤ 1024) (hd : Draws d (6000 ^ 2) 48000) :
    15 / 16 ≤ (Counter.key 29826162 s d Witness.uniform).win Counter.apart (fun _ _ _ => true) (9 * 29826162) (average 49)
      (2 ^ 28) := by
  simpa only [Counter.lone_sure, Finset.sum_const_zero, add_zero] using share _ _ _ _ _ _ _ (9 * 29826162)
    (Counter.key 29826162 s d Witness.uniform) Counter.apart (fun _ _ _ => true) false (fun _ => 29826162)
    (Counter.short _ s d _ hs hd) Witness.uniform_fair Witness.uniform_ball (by simp)

/-- **Control.** At the size 1,024 the averaging bound says nothing after `2^26` responses. -/
theorem narrow_count_void : 1 ≤ bound 6 49 (2 ^ 26) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000 := by
  have h1 : Real.exp 3 ≤ 3072 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have h2 : 1 / 3072 ≤ Real.exp (-3) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 3) h1
  unfold bound
  refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.2 ?_)) (by norm_num))
  norm_num

end LowerBounds.Copies.Wide.Witness
