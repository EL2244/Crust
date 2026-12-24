import Ml87.Glaze.Common.Tools.Subgaussian
import Common.Tools.QuadraticBasis
-- A copy of `Common.Tools.GaussQuadratic`, cut to what is used here, with no constant changed.
/-! # Discrete Gaussian masses at different widths -/
noncomputable section
namespace Common.Subgaussian
open Classical Finset Real
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- The mass at width `s` is the mass at width 2 times a Gaussian factor, up to a constant. -/
theorem gauss_eq_two {s : ℝ} (hs : 0 < s) (z : ℤ) : gauss s 0 z =
    .ofReal (Gauss.theta 2 0 / Gauss.theta s 0) * gauss 2 0 z *
      .ofReal (exp ((1 / 4 - 1 / s ^ 2) * (z : ℝ) ^ 2 / 2)) := by
  have t2 := Gauss.theta_pos (show (0 : ℝ) < 2 by norm_num) 0
  have ts := Gauss.theta_pos hs 0
  rw [Gauss.gauss_apply hs.ne', Gauss.gauss_apply (by norm_num : (2 : ℝ) ≠ 0),
    ← ENNReal.ofReal_mul (div_nonneg t2.le ts.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg t2.le ts.le) (div_nonneg (Gauss.rho_pos _ _).le t2.le))]
  congr 1
  unfold Gauss.rho
  have key : ∀ a b c' : ℝ, a = b + c' → ∀ t2 ts : ℝ, t2 ≠ 0 → ts ≠ 0 → exp a / ts = t2 / ts * (exp b / t2) * exp c' := by
    intro a b c' h t2 ts h2 h3; rw [h, exp_add]; field_simp
  apply key _ _ _ _ _ _ t2.ne' ts.ne'
  have := hs.ne'
  field_simp; ring
end Common.Subgaussian
