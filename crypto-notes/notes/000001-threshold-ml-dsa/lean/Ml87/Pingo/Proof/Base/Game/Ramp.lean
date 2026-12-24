import Ml87.Pingo.Statement.Base.Keys
import Ml87.Common.Dist
-- A copy of `Pingo.Game.Ramp`, cut to what is used here.
/-! A key on a ramp: the chance that a program accepts, and its mean over a sample. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset MeasureTheory Common Common.Gauss Pingo.Ramp JointTest Coin
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U : Finset (Fin ρ.N)} {α : Type}

/-- The chance that a program accepts. -/
def chance (p : Common.P Prop) : ℝ≥0∞ := Common.law p (fun _ => none) True
theorem ofReal_pr (p : Common.P Prop) : .ofReal (Pr p) = chance p := ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
theorem chance_sample (l : PMF α) (f : α → Common.P Prop) : chance (sample l >>= f) = mean l fun x => chance (f x) := PMF.bind_apply ..
end Pingo.Game.Ramp
