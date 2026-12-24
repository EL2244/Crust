import Ml87.Pingo.Statement.Base.Embeds
-- A copy of `Pingo.Statement.Continuous`, cut to what is used here.
/-! # Pingo: the change to normal form for continuous distinguishers -/
noncomputable section
namespace Pingo
open Classical Finset Function Real MeasureTheory
open Common Common.Threshold Coin JointTest Ramp
open scoped ENNReal

/-- The change to normal form. It gives up if `A₀` is singular, and else runs `D` on `B = -A₁ A₀⁻¹` and `b₁ + B b₀`. -/
def normalForm (D : Mat → RealPair → Vec 8 Fq → ℝ≥0∞) : Continuous := fun A f b =>
  if h : Bijective A.1.app ∧ ∃ B : Mat, ∀ x, B.app (A.1.app x) = -A.2.app x then D h.2.choose f (b.2 + h.2.choose.app b.1) else 0

end Pingo
