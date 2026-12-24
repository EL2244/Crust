import Ml87.Pingo.Proof.Base.Game.Ramp.Round
import Ml87.Pingo.Statement.Base.Keys
-- A copy of `Pingo.Game.Ramp.Sides`, cut to what is used here.
/-! Means around a shifted centre, and the parts of a shifted pair. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset MeasureTheory Common Common.Gauss Pingo.Ramp JointTest Coin
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U : Finset (Fin ρ.N)}

theorem measurable_near {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) (h2 : σ.2 ≠ 0) (u : RealPair) (Ψ : Pair → ℝ≥0∞) :
    Measurable fun f : RealPair => mean (around σ ((1024 : ℝ) • f + u)) Ψ := by
  refine Measurable.tsum fun z => Measurable.mul_const ?_ _
  simp only [around, indep₂_apply]
  exact (Finset.measurable_prod _ fun i _ => (measurable_gauss h1 _).comp (by fun_prop)).mul
    (Finset.measurable_prod _ fun i _ => (measurable_gauss h2 _).comp (by fun_prop))
theorem mean_around_add {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) (h2 : σ.2 ≠ 0) (u : RealPair) (t : Pair) (Ψ : Pair → ℝ≥0∞) :
    mean (around σ (u + real t)) Ψ = mean (around σ u) fun z => Ψ (z + t) := by
  have e (z : Pair) : around σ (u + real t) (z + t) = around σ u z := by
    refine (indep₂_apply ..).trans (Eq.trans ?_ (indep₂_apply ..).symm)
    refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
    · exact (gauss_add_int h1 (u.1 i) (t.1 i) (z.1 i + t.1 i)).trans (by rw [add_sub_cancel_right])
    · exact (gauss_add_int h2 (u.2 i) (t.2 i) (z.2 i + t.2 i)).trans (by rw [add_sub_cancel_right])
  generalize around σ (u + real t) = p, around σ u = p' at e
  rw [mean, mean, ← (Equiv.addRight t).tsum_eq]
  exact tsum_congr fun z => congrArg (· * Ψ (z + t)) (e z)
theorem frac_add (x r : Pair) : frac (x + (1024 : ℤ) • r) = frac x :=
  Prod.ext (funext fun _ => Int.add_mul_emod_self_left ..) (funext fun _ => Int.add_mul_emod_self_left ..)
theorem int_add (x r : Pair) : int (x + (1024 : ℤ) • r) = r + int x :=
  Prod.ext (funext fun _ => (Int.add_mul_ediv_left _ _ (by norm_num)).trans (add_comm ..))
    (funext fun _ => (Int.add_mul_ediv_left _ _ (by norm_num)).trans (add_comm ..))

end Pingo.Game.Ramp
