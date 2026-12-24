import Ml87.Glaze.Common.Tools.GaussTheta
-- A copy of `Rime.Estimates.Proof.GaussJoin`, cut to what is used here, with no constant changed.
open Common Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Classical Real
open scoped ENNReal

theorem rho_sqrt {v : ℝ} (hv : 0 ≤ v) (x : ℝ) : rho √v x = exp (-x ^ 2 / (2 * v)) := by
  unfold rho; rw [Real.sq_sqrt hv]
theorem join {v D : ℝ} (hv : 0 < v) (hD : 0 < D) (c x z : ℝ) : rho √v z * rho √D (x - c * z) =
    rho √(D + c ^ 2 * v) x * rho √(v * D / (D + c ^ 2 * v)) (z - c * v * x / (D + c ^ 2 * v)) := by
  have hE : 0 < D + c ^ 2 * v := by positivity
  rw [rho_sqrt hv.le, rho_sqrt hD.le, rho_sqrt hE.le, rho_sqrt (by positivity), ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring
theorem tsum_rho {s : ℝ} (hs : s ≠ 0) (m : ℝ) : ∑' z : ℤ, ENNReal.ofReal (rho s (z - m)) = .ofReal (theta s m) :=
  tsum_weights hs m
end Rime.Estimates.Grid
