import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Plan
/-! # Part (b) on real messages: the steps give the split -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links (guesses)
open Net (Seat rivals)
open scoped ENNReal
set_option exponentiation.threshold 600

attribute [local irreducible] wary outset verdict cell in
theorem parts_of (first : Wary) (went : Went) (agrees : Agrees) (lies : Lies) : Parts := fun T N J loads E F c shown A qH q M m => by
  intro h1 h2 h3 plain fair u
  have t0 : 0 ≤ Rounds.tosses q m := by unfold Rounds.tosses; positivity
  have g0 : 0 ≤ guesses q M := by unfold guesses; positivity
  have e1 : 1 ≤ ENNReal.ofReal (Real.exp (N * 2 ^ (-75.79 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  have nonneg (h : Seat N) : 0 ≤ ((Rounds.afterwards T J loads F c h).real (Keygen.Program.rules N N (rivals N h) 0 1)).chance
    (cell T loads F c J h A) := ENNReal.toReal_nonneg
  have sum0 (h : Seat N) := add_nonneg (add_nonneg (nonneg h) t0) (mul_nonneg zero_le_two g0)
  have tags : (128 * M / 2 ^ 256 : ℝ≥0∞) ≤ .ofReal (guesses q M) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (show (128 * M / 2 ^ 256 : ℝ) ≤ guesses q M by
      unfold guesses; exact le_add_of_nonneg_right (by positivity)))
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    simp only [ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun h _ => sum0 h)), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_sum_of_nonneg fun h _ => sum0 h, mul_sum]
  refine (first T N J loads E F c A qH q M m h1 h2 h3 u).trans (sum_le_sum fun h l => ?_)
  rw [ENNReal.ofReal_add (add_nonneg (nonneg h) t0) (mul_nonneg zero_le_two g0), ENNReal.ofReal_add (nonneg h) t0, mul_add, mul_add, add_right_comm,
    two_mul, ENNReal.ofReal_add g0 g0, ← Net.string_law (rivals N h) ∅, mean_map]
  refine add_le_add (le_trans (mean_mono _ fun s _ => ?_) (((mean_add_const ..).le).trans (add_le_add (lies T N J loads E F c h A h3)
    (le_mul_of_one_le_left' e1)))) (le_mul_of_one_le_left' e1)
  have a := agrees T N J loads E F c h shown A qH q M m s (fun f v x t => ind (v.1.went h.party ≠ none) *
    Channels.win (ro (Wire.Cell.law J.late)) ((Rounds.host T J loads F c h).last f x) t) h3 plain fair u
    fun _ _ _ _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)
  have b := went T N J loads E F c h A qH q M m (Net.string s) h1 h2 h3 (mem_filter.1 l).2 u
  refine le_trans (le_of_eq ((mean_congr _ fun r _ => ?_).trans (mean_add ..))) ((add_le_add a b).trans ?_)
  · unfold verdict
    by_cases q : r.2.1.1.went h.party = none
    · rw [ind_neg fun n => n q, ind_pos q, zero_mul, zero_add, one_mul]
    · rw [ind_pos q, ind_neg q, zero_mul, add_zero, one_mul]
  · rw [add_assoc]
    unfold verdict
    exact add_le_add_right (add_le_add_left tags _) _
end Graupel.Adaptive.Keygen.RoundsBack.Part
