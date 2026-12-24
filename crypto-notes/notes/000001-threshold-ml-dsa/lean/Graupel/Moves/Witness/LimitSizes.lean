import Graupel.Moves.Witness.LimitSpec
import Graupel.Moves.Witness.LimitTools
/-! # The figure of the bound for few calls, and a toy KEM -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Real Graupel.Proof.Two.Flood Graupel.Sizes Graupel.Adaptive.Sizes Common
set_option exponentiation.threshold 300

theorem fails_le : (2 : ℝ) ^ (-174.8 : ℝ) ≤ 2 ^ (-175 : ℤ) * 1.149 := two_le (-175) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- The power in the bound, when the calls are few. -/
theorem power_few {n : ℝ} (pos : 0 ≤ n) (few : n ≤ 1 / 2 ^ 158) : (1.048 * (n + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-137 : ℤ) * 1.516 := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (power_le (a := -136.5) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add few least_le)
    (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)).trans
    (two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem least_le' {k : ℕ} {r : ℝ} (most : k ≤ 128) (small : r ≤ 1 / 2 ^ 158) : least 4 (1794 + k) (2 ^ (-130.91 : ℝ)) r ≤ 2 ^ (-130.8 : ℝ) := by
  have k' : (k : ℝ) ≤ 128 := by exact_mod_cast most
  have n : 0 ≤ Adaptive.calls 4 (1794 + k) ∧ Adaptive.calls 4 (1794 + k) ≤ 2 ^ 69 := by
    unfold Adaptive.calls; push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have d := power_few (n := Adaptive.calls 4 (1794 + k) / 2 ^ 255) (by linarith [n.1]) (by linarith [n.2])
  have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := error_le'
  simp only [least, bound, rejection_zero, zero_add]
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = x at d ⊢
  norm_num at c d e ⊢; linarith [n.2]
theorem rates : Rates := by
  refine ⟨⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩, fun _ _ _ => rfl, ?_, fun _ _ c => ?_,
    fun _ _ => ⟨⟨kinds, fun _ _ => Classical.arbitrary _⟩, rfl⟩⟩
  · refine (congrArg ENNReal.toReal (Adaptive.Control.fixed_false _ ?_)).le
    exact fun _ _ => decide_eq_false (· rfl)
  · refine (@odds_sample _ (unif Key) (· = c) fun _ => Classical.propDecidable _).trans_le ?_
    rw [mean_ind_eq, unif_key]; simp
end Graupel.Reshare.Moves.Control.Paths
