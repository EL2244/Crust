import Ml87.Glaze.Common.Tools.GaussTheta
-- A copy of `Shared.Games.Tab.Join`, cut to what is used here, with no constant changed.
open Common.Gauss

noncomputable section
namespace Shared.Games.Annex.Tab
open Classical Finset Real
open scoped ENNReal

theorem square_join {s1 s2 s' k z a : ℝ} (h1 : 0 < s1) (h2 : 0 < s2)
    (hs : s' ^ 2 = s1 ^ 2 + k ^ 2 * s2 ^ 2) :
    rho s1 (z - k * a - 0) * rho s2 (a - 0) = rho s' (z - 0) * rho (s1 * s2 / s') (a - k * s2 ^ 2 * z / s' ^ 2) := by
  unfold rho
  rw [← exp_add, ← exp_add]; congr 1
  rw [div_pow, mul_pow, hs]
  have : s1 ^ 2 + k ^ 2 * s2 ^ 2 ≠ 0 := by positivity
  field_simp; ring

theorem add_apply (p p' : PMF ℤ) (k z : ℤ) :
    (do let v ← p; let a ← p'; pure (v + k * a) : PMF ℤ) z = ∑' a, p (z - k * a) * p' a := by
  show (p.bind fun v => p'.bind fun a => PMF.pure (v + k * a)) z = _
  simp only [PMF.bind_apply, PMF.pure_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (z - k * a)]
  · simp
  · intro v hv
    rw [if_neg (fun h => hv (by omega))]; simp

end Shared.Games.Annex.Tab
