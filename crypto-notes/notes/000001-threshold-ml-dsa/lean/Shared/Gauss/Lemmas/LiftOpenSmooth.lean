import Common.Smoothing.Proof.Variance
open Common.Smoothing

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators Real

namespace Shared.Mldsa.LiftOpen

theorem control_theta_gt {u : ℝ} (hu : 0 < u) : √(2 * π * u) < theta u 0 := by
  have he : 0 < eps u := (summable_eps hu).tsum_pos (fun k => by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le) 1 (by simp [Real.exp_pos])
  have hA : 0 < √(2 * π * u) := Real.sqrt_pos.2 (by positivity)
  rw [theta_zero hu]
  nlinarith

end Shared.Mldsa.LiftOpen
