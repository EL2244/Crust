import MoulinCores.Proof.Engine.First.Over
import MoulinCores.Proof.Engine.First.RightJoin
import MoulinCores.Proof.Engine.First.LeftMoves
import MoulinCores.Proof.Engine.First.Batch
import MoulinCores.Proof.Engine.First.Pass
import MoulinCores.Proof.Engine.First.SendsLate
import MoulinCores.Proof.Engine.First.Star
import MoulinCores.Proof.Engine.First.CoreLeft
import MoulinCores.Proof.Engine.First.CoreSimAll
import MoulinCores.Proof.Engine.First.CoreRight
import MoulinCores.Proof.Engine.First.TauRight

/-! # The functionality on the programs with tags gives the ideal batches of the first kind -/
namespace MoulinCores.Run

theorem First.overRuns (good : ProgramsGood) : First.OverRuns :=
  First.overRuns_of good starLeft (@clientLeft ·) (@coreLeft ·) (@coreSim_holds ·) (@coreRight ·) (@tauRight ·)
    fun _ _ => clientRight firstSmall firstPass firstSends

end MoulinCores.Run
