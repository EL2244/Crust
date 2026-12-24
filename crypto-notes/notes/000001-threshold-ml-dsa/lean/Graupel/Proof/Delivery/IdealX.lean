import Common.Regularity.Proof.Ring
import Graupel.Proof.TwoRowsLimbs
import Graupel.Statement.Delivery.Attempt
/-! # Graupel: the premise that makes the hint a factor

The weight of the hint reads the matrix A and the pads, which nothing else in the test reads but the second part, whose
tail is small. `HintFactor0` says that, for each fixed key, challenge and typical shares of the nonce, the hint is heavy
with chance at most h over A and the pads. `idealX_at` in IdealXCond turns this premise into the rate of the
generator's ideal game, with 1 - h as a factor. -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

/-- The law of the matrix and the pads. -/
def padLaw : PMF (Mat × (Party → Vec 6 Fq)) := (unif Mat).bind fun A => (unif (Party → Vec 6 Fq)).map fun P => (A, P)
/-- At rank 0: for each fixed key, challenge and typical shares, the hint at the offset of least score
is heavier than 55 with chance at most h over the matrix and the pads. -/
def HintFactor0 (n : ℕ) (Typ : Finset Party → Pair → Challenge → (Party → Pair) → Prop) (h : ℝ) : Prop :=
  ∀ (S : Finset Party) (s : Pair) (c : Challenge) (y : Party → Pair), S.Nonempty → #S ≤ n → s ∈ testedKey.support →
    GoodChallenge c → Typ S s c y →
    padLaw.toOuterMeasure {x | 55 < weight (responseClear S x.1 s y x.2 0 c).h} ≤ ENNReal.ofReal h
end Graupel.Luck.Ideal
