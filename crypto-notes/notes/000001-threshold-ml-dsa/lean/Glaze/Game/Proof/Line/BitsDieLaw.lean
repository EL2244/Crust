import Glaze.Game.Proof.Line.Loops
/-! # Two ways from fair bits to a number below a bound -/
noncomputable section
set_option linter.unusedVariables false
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Heavy
open Finset hiding image
open scoped ENNReal

theorem sum_mod (φ : ℕ → ℝ≥0∞) (m : ℕ) : ∀ k : ℕ, ∑ x ∈ range (k * m), φ (x % m) = k * ∑ i ∈ range m, φ i
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_mod φ m k, Nat.cast_succ, add_mul, one_mul]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hi)])
/-- The remainder of a long uniform number. -/
theorem excess_mod (n N : ℕ) [NeZero N] :
    Common.excess ((Common.unif (Fin (n + 1))).map Fin.val) ((Common.unif (Fin N)).map fun x => x.val % (n + 1)) ≤ (n + 1 : ℕ) / N :=
  excess_le_of_means fun φ one => by
    rw [mean_map, mean_map, mean_unif, mean_unif, Fintype.card_fin, Fintype.card_fin, Fin.sum_univ_eq_sum_range φ,
      Fin.sum_univ_eq_sum_range fun x => φ (x % (n + 1))]
    have a := (sum_mod φ (n + 1) (N / (n + 1))).ge.trans (sum_le_sum_of_subset (range_subset_range.2 (Nat.div_mul_le_self N (n + 1))))
    have b : ∑ i ∈ range (n + 1), φ i ≤ (n + 1 : ℕ) := (sum_le_card_nsmul _ _ 1 fun i _ => one i).trans (by simp)
    have c : (N : ℝ≥0∞) ≤ ((N / (n + 1) : ℕ) + 1) * (n + 1 : ℕ) := by
      have := Nat.lt_div_mul_add (a := N) n.succ_pos
      exact_mod_cast this.le.trans_eq (Nat.succ_mul ..).symm
    rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 (NeZero.ne N))) (.inl (ENNReal.natCast_ne_top N))]
    refine (mul_le_mul_right c _).trans ?_
    rw [mul_left_comm, ENNReal.div_mul_cancel (Nat.cast_ne_zero.2 n.succ_ne_zero) (ENNReal.natCast_ne_top _), add_mul, one_mul]
    exact add_le_add a b
/-- A number of `s` bits, kept if it is at most `n`. -/
def tryBits (n s : ℕ) : PMF (Option ℕ) := (Common.unif (Fin (2 ^ s))).map fun x => if x.val ≤ n then some x.val else none
theorem excess_tries {n s : ℕ} (lo : 2 ^ s ≤ 2 * (n + 1)) (hi : n < 2 ^ s) (t : ℕ) :
    Common.excess ((Common.unif (Fin (n + 1))).map Fin.val) (loop (tryBits n s) (pure 0) t) ≤ 2⁻¹ ^ t := excess_le_of_means fun φ one => by
  have e : tryBy ((Common.unif (Fin (2 ^ s))).map Fin.val) (fun b => pure (decide (b ≤ n))) = tryBits n s := by
    rw [tryBy, tryBits, PMF.bind_map]
    exact congrArg _ (funext fun x => (PMF.pure_map ..).trans (by simp))
  have k (b : ℕ) : (pure (decide (b ≤ n)) : PMF Bool) true = ind (b ≤ n) := by
    rw [← mean_ind_eq, mean_pure']; exact ind_congr (by simp)
  have m (F : ℕ → ℝ≥0∞) : (mean ((Common.unif (Fin (2 ^ s))).map Fin.val) fun b => ind (b ≤ n) * F b) = (∑ i ∈ range (n + 1), F i) / (2 ^ s : ℕ) := by
    rw [mean_map, mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range fun b => ind (b ≤ n) * F b,
      ← sum_subset (range_subset_range.2 (show n + 1 ≤ 2 ^ s from hi)) fun i _ g => by rw [ind, if_neg (by simpa [Nat.lt_succ_iff] using g), zero_mul]]
    exact congrArg (· / _) (sum_congr rfl fun i g => by rw [ind, if_pos (Nat.lt_succ_iff.1 (mem_range.1 g)), one_mul])
  have m1 : (mean ((Common.unif (Fin (2 ^ s))).map Fin.val) fun b => ind (b ≤ n)) = (n + 1 : ℕ) / (2 ^ s : ℕ) := by simpa using m fun _ => 1
  have := Draws.le_retry ((Common.unif (Fin (2 ^ s))).map Fin.val) (fun b => pure (decide (b ≤ n))) (F := φ) (a := 2⁻¹)
    (mean_le_one ((Common.unif (Fin (n + 1))).map Fin.val) one) (by
      simp only [k, m1]
      rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (ENNReal.natCast_ne_top _)), mul_comm, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul' (by exact_mod_cast lo)) (by
      simp only [k, m1, m]
      rw [mean_map, mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range φ, ← mul_div_assoc,
        ENNReal.div_mul_cancel (Nat.cast_ne_zero.2 n.succ_ne_zero) (ENNReal.natCast_ne_top _)]) t 0
  rwa [retry, e, ENNReal.one_sub_inv_two] at this

end Glaze.Game.Line
