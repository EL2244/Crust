import MoulinTables.Proof.Two.Join
import MoulinTables.Proof.Two.Steps
import MoulinTables.Proof.Two.Detach
import MoulinTables.Proof.Two.Flat
import MoulinTables.Proof.Two.Late
import MoulinTables.Proof.Two.Errors
import MoulinTables.Proof.Two.Verdict
import MoulinTables.Proof.Two.Ruled
import MoulinTables.Proof.Two.Use.Strong
import MoulinTables.Proof.Ball
import MoulinTables.Proof.Balls
import MoulinTables.Proof.Early
import MoulinTables.Proof.Small
import MoulinTables.Proof.Tilt
import MoulinTables.Proof.Swap
import MoulinTables.Proof.Tests.One

/-! # The theorem in two rounds, from the claims on the test -/
namespace MoulinTables.Two

theorem unforgeable_of (spread : MostSpread) (matrices : MoulinCores.GoodMatrices) (tables : TableBounds) (shifts : Shifts) (errors : KnownErrors) (test : Verdict) : Unforgeable :=
  unforgeable stepCounts (stepRuled strongUse spread matrices) stepFresh ordinaryBall mostBalls stepEarly stepSmall (stepTilt (oneTest tables) shifts) stepSwap stepDetach
    stepFlat stepLate stepThrough stepSame (formOk errors test)

end MoulinTables.Two
