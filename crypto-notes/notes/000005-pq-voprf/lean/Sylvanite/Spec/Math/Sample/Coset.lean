import Sylvanite.Spec.Math.Sample.Defs
/-! The error of one coordinate of the variable-centre sampler. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Real Sylvanite.Privacy Sylvanite.Spec.Sample

/-- The error of one coset sample, for fine width `S` and a centre known to within `err`. -/
noncomputable def cosetErr (κ : ℕ) (S err : ℝ) : ℝ :=
  π / (4 * S ^ 2) + 4 * (1 / 2 ^ 64 + 2 ^ κ * err) / S + 1 / 2 ^ 150

end Sylvanite.Sample
