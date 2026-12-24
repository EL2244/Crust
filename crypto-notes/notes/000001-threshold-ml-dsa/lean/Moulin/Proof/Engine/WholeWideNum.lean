import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Engine.Simulator
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts.Wide
open Classical Shared.Games _root_.Common MoulinUnaided.Box Finset Real
open Common.Gains (quantum)
open _root_.Common (Gains)
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 100000
variable {n d h M nb : ℕ}
theorem floor_le (hb : nb ≤ 2 ^ 64) : 0 ≤ soundnessError nb ∧ soundnessError nb ≤ 0.711 / 2 ^ 66 := by
  have hb : (nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have a : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.71 / 2 ^ 130 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (show (-130.7 : ℝ) ≤ -130.5 by norm_num)).trans ?_
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← rpow_natCast, ← rpow_mul zero_le_two,
      show (-130.5 * (2 : ℕ) : ℝ) = -(261 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  have b : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have c := mul_le_mul hb a (by positivity) (by positivity)
  refine ⟨by unfold soundnessError; positivity, ?_⟩
  unfold soundnessError
  generalize (1 : ℝ) / 2 ^ 93000 = u at *
  norm_num at b c ⊢
  linarith
theorem ratio_le (hb : nb ≤ 2 ^ 64) : 1 ≤ factor nb ∧ factor nb ≤ 1.0005 := by
  have hb : (nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have a : (2 : ℝ) ^ (-75.77 : ℝ) ≤ 1 / 2 ^ 75 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (show (-75.77 : ℝ) ≤ -(75 : ℕ) by norm_num)).trans ?_
    rw [rpow_neg zero_le_two, rpow_natCast, one_div]
  have c := mul_le_mul hb a (by positivity) (by positivity)
  refine ⟨one_le_exp (by positivity), (exp_le_exp.2 c).trans ((exp_bound_div_one_sub_of_interval (by positivity)
    (by norm_num)).trans (by norm_num))⟩
theorem tail_le (hb : nb ≤ 2 ^ 64) : (nb : ℝ) * 2 ^ (-135 : ℝ) ≤ 1 / 2 ^ 71 := by
  have hb : (nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  rw [show (-135 : ℝ) = -(135 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by norm_num)
end MoulinUnaided.Whole.Parts.Layouts.Wide
