import Ml87.Common.Hardness
-- A copy of `Common.Ladder.Statement.Convolve`, cut to what is used here.
/-! # Climbing to ML-DSA-87's own MLWE -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A S T : Type} {R : Q → Type}

/-- The uniform distribution on `[-2, 2]`. -/
abbrev nine : PMF ℤ := interval (-2) 4

/-- The probability that `D` accepts in one run of `mlweR`, where `b A e'` gives the sample. -/
def runR (a1 a2 : ℝ) (D : Mat → Vec 7 ℝ × Vec 8 ℝ → Vec 8 Fq → ℝ≥0∞) (b : Mat → Pair → PMF (Vec 8 Fq)) : ℝ :=
  (∫⁻ e, mean (unif Mat) (fun A => mean (b A (fun i => round (e.1 i), fun i => round (e.2 i)))
    (D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)))) ∂(normal 7 a1).prod (normal 8 a2)).toReal
/-- The real run and the uniform run. -/
def realR (a1 a2 : ℝ) (D : Mat → Vec 7 ℝ × Vec 8 ℝ → Vec 8 Fq → ℝ≥0∞) : ℝ := runR a1 a2 D fun A e => pure (image A e)
def uniformR (a1 a2 : ℝ) (D : Mat → Vec 7 ℝ × Vec 8 ℝ → Vec 8 Fq → ℝ≥0∞) : ℝ := runR a1 a2 D fun _ _ => unif _
end Common.Ladder
