import MoulinTables.Proof.Join
import MoulinTables.Proof.Counts
import MoulinTables.Proof.Fresh
import MoulinTables.Proof.Ball
import MoulinTables.Proof.Balls
import MoulinTables.Proof.Early
import MoulinTables.Proof.Small
import MoulinTables.Proof.Tilt
import MoulinTables.Proof.Swap
import MoulinTables.Proof.Detach
import MoulinTables.Proof.Flat
import MoulinTables.Proof.Same
import MoulinTables.Proof.Tests.One
import MoulinTables.Proof.Tests.Form
import MoulinTables.Proof.Late
import MoulinTables.Proof.Ruled.Top
import MoulinTables.Proof.Use.Strong
import MoulinTables.Proof.Spread
import MoulinCores.Proof.Matrices

/-! # The steps, joined -/
namespace MoulinTables

theorem unforgeable_of (table : TableBounds) (shifts : Shifts) (verdict : Verdict) (errors : KnownErrors) : Unforgeable :=
  unforgeable stepCounts (stepRuled strongUse mostSpread MoulinCores.goodMatrices) stepFresh ordinaryBall mostBalls stepEarly stepSmall (stepTilt (oneTest table) shifts) stepSwap stepDetach
    stepFlat stepLate stepThrough stepSame (threeOk verdict errors)

end MoulinTables
