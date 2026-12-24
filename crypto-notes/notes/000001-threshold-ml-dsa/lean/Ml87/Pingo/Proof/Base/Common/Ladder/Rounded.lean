import Ml87.Common.Hardness
-- A copy of `Common.Ladder.Proof.Rounded`, cut to what is used here.
/-! # The rounded part and the fraction of a real vector -/
noncomputable section
namespace Common.Ladder
open Classical Function MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Reals := Vec 7 ℝ × Vec 8 ℝ
def rounded (e : Reals) : Pair := (fun i => round (e.1 i), fun i => round (e.2 i))
def fraction (e : Reals) : Reals := (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
variable {D : Mat → Reals → Vec 8 Fq → ℝ≥0∞}
instance (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance

end Common.Ladder
