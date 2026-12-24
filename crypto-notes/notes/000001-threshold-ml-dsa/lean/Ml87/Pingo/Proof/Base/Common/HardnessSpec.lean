import Ml87.Common.Hardness
-- A copy of `Common.Hardness`, cut to what is used here.
/-! # The assumptions -/
noncomputable section
namespace Common
open Classical Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Q A S T α β : Type} {R : Q → Type} {n N : ℕ}

namespace World
end World

namespace World
variable (W : World)
end World
/-- MLWE with a rounded continuous secret: for uniform `A` and `e` with Gaussian parts of widths `a1` and `a2`, tell
`(A, f, A e₁' + e₂')` from `(A, f, uniform)`, where `e' = round(e)` and `f = e - e'`. `D` gives the probability that the
distinguisher accepts, so each claim takes it measurable and at most 1. Given `f`, the secret is a discrete Gaussian
around `-f`. At the sizes of ML-DSA-65 the problem is an intermediate step from Hint-MLWE, and `Ladder.RoundedSecret` reduces it further, at a loss of about a bit from width 6 on. No
claim states either step at the sizes of ML-DSA-87. Since `D` is a
function on exact reals and no program, finite precision and the cost of these two steps are outside the claims. -/
def mlweR (a1 a2 : ℝ) (D : Mat → Vec 7 ℝ × Vec 8 ℝ → Vec 8 Fq → ℝ≥0∞) : ℝ :=
  let run (b : Mat → Pair → PMF (Vec 8 Fq)) := ∫⁻ e, mean (unif Mat) (fun A =>
    mean (b A (fun i => round (e.1 i), fun i => round (e.2 i)))
      (D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)))) ∂(normal 7 a1).prod (normal 8 a2)
  |(run fun A e => pure (image A e)).toReal - (run fun _ _ => unif _).toReal|

namespace World
variable (W : World)
end World

namespace SigScheme
variable (Γ : SigScheme Q R) (E : Env Q R)
end SigScheme
namespace World
variable (W : World)
end World

end Common
