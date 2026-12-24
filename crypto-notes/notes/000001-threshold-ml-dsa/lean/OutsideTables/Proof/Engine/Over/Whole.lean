import OutsideTables.Proof.Engine.Whole
import OutsideTables.Proof.Engine.Over.Values
import OutsideTables.Proof.Engine.Over.LawTouch
import OutsideTables.Proof.Engine.Over.Normal
import OutsideTables.Proof.Engine.Over.Trim
import OutsideTables.Proof.Engine.Over.Late
import OutsideTables.Proof.Engine.Over.Clash
import OutsideTables.Proof.Engine.Over.SimSmall
import OutsideTables.Proof.Engine.Over.SimHand
import OutsideTables.Proof.Engine.Over.Join

/-! # The functionality on the program gives the ideal batches -/
namespace OutsideTables.Run

theorem overDraws : OverDraws := fun _ _ _ _ _ _ _ P _ _ _ _ J hP =>
  over_by normal stepTrim stepLate stepClash (stepSim_of simSmall (simTouch lawTouch) (simEngine valuesShown) (simHand valuesOut) simLate) P J hP
theorem overRuns : OverRuns := overRuns_of overDraws

end OutsideTables.Run
