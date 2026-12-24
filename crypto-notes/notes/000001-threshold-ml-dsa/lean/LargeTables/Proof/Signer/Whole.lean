import LargeTables.Proof.Signer.Join
import LargeTables.Proof.Signer.Counts
import LargeTables.Proof.Signer.Fresh
import LargeTables.Proof.Signer.Early
import LargeTables.Proof.Signer.Small
import LargeTables.Proof.Signer.Tilt
import LargeTables.Proof.Signer.Swap
import LargeTables.Proof.Signer.Detach
import LargeTables.Proof.Signer.Flat
import LargeTables.Proof.Signer.Same
import LargeTables.Proof.Signer.Tests.One
import LargeTables.Proof.Signer.Late
import LargeTables.Proof.Signer.Ruled.Top
import LargeTables.Proof.Signer.Use.Strong
import LargeTables.Proof.Signer.Verdict
import LargeTables.Proof.Signer.Far
import MoulinTables.Proof.Ball
import MoulinTables.Proof.Balls
import MoulinTables.Proof.Spread
import MoulinTables.Proof.TableBounds
import MoulinCores.Proof.Matrices

/-! # The steps, joined -/
namespace LargeTables.Signer

theorem unforgeable' : Unforgeable :=
  unforgeable stepCounts (stepRuled strongUse MoulinTables.mostSpread MoulinCores.goodMatrices) stepFresh MoulinTables.ordinaryBall MoulinTables.mostBalls
    stepEarly stepSmall (stepTilt (oneTest MoulinTables.tableBounds) MoulinTables.shifts) stepSwap stepDetach stepFlat stepLate stepThrough stepSame
    (largeFine verdict farEnd)
theorem inNumbers' : InNumbers := inNumbers unforgeable'

end LargeTables.Signer
