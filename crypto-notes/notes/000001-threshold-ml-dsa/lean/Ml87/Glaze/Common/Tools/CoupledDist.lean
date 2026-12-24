import Ml87.Glaze.Common.Tools.Coupled
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `Common.Tools.CoupledDist`, cut to what is used here, with no constant changed.
/-! # Couplings along equality give ratios -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {α : Type} {k δ : ℝ≥0∞} {p p' : PMF α}

namespace Coupled
theorem ratioLe (c : Coupled Eq k 0 p p') : RatioLe k p p' :=
  ratioLe_of_means fun φ h1 => by simpa using c φ φ h1 fun a b e => e ▸ le_rfl
end Coupled
end Common
