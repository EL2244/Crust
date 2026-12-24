import Ml87.Common.Ladder.Statement.Forgery
import Ml87.Common.Ladder.Statement.Convolve
-- A copy of `Common.Ladder.Statement.Plant` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One SelfTargetMSIS target for many keys on one matrix, by a wide shift

The verifier reads only the high part `t₁`, which has 20,480 bits. The bound of ML-DSA-87's SelfTargetMSIS leaves room on the
side of `z` for a shift `g` with coefficients in `[-4089, 4089]`, which has 23,292 bits: `524167 + 60 · 4089 = 769507` is at most
`769537 = 523777 + 60 · 4096`, and 4,090 is too wide. So the high part of `t + A g` is statistically near to that of a uniform
vector, in the mean over `A` and `t` (at `A = 0` it is far). -/
noncomputable section
namespace Common.Ladder
open Classical Finset
open scoped BigOperators
variable {W : World} {N : ℕ}

/-- The shift: coefficients uniform on `[-4089, 4089]`. -/
def wideShift : PMF (Vec 7 ℤ) := boxInt 7 (-4089) 8178
/-- A key with the high part of `t + A g` and a fresh low part. -/
def plantedKey (A : Mat) (t : Vec 8 Fq) (g : Vec 7 ℤ) : PMF (Vec 8 Fq) := refill (high (t + A.app (modq g)))
/-- The distance of a planted key from a uniform one, given the matrix and the target, in the mean over the target. -/
def plantGap (A : Mat) : ℝ := 𝔼 t, statDist (wideShift.bind (plantedKey A t)) (unif (Vec 8 Fq))
/-- The mean of that distance over the world's matrix. -/
def World.plantLoss (W : World) : ℝ := (mean (W.env.law W.matrix) fun a => .ofReal (plantGap a.2)).toReal
/-- The term is under `2^-190` for a uniform matrix. For a fixed ExpandA it is the mean of `plantGap` over a uniform seed.
No claim bounds it for the standard's function, where it is an assumption on SHAKE128. A constant seed needs `plantGap`
at its own matrix, and a seed chosen among `n` needs `n` times the mean. -/
def PlantedSize : Prop := 𝔼 A, plantGap A ≤ 1 / 2 ^ 190 ∧ World.plantLoss .rom ≤ 1 / 2 ^ 190 ∧
  (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), World.plantLoss (.romWith ν) ≤ 1 / 2 ^ 190) ∧
  ∀ H expandA, World.plantLoss (.plain H expandA) = 𝔼 rho, plantGap (expandA rho)
end Common.Ladder
