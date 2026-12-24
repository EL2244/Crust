import RobustTables.Proof.Batches.Over.Join
import RobustTables.Proof.Batches.Over.Normal
import RobustTables.Proof.Batches.Over.Eager
import RobustTables.Proof.Batches.Over.Local
import RobustTables.Proof.Batches.Over.Law
import RobustTables.Proof.Batches.Over.Engine
import RobustTables.Proof.Batches.Over.Small
import RobustTables.Proof.Batches.Over.Touch
import RobustTables.Proof.Batches.Over.Collect
import RobustTables.Proof.Batches.Over.Cover.Pass
import RobustTables.Proof.Batches.Over.Front.Held
import RobustTables.Proof.Batches.Over.Late.Lists
import RobustTables.Proof.Batches.Program.Runs

/-! # From the functionality to ideal batches -/
namespace RobustTables.Batch
open Over

theorem overRuns_of (e : Eager) : OverRuns :=
  over_of normal e locally lawGuess (simSmall_of (engineStep_of valuesShown)) simTouch (simCollect_of valuesOut) simCover simFront simLate
theorem overRuns : OverRuns := overRuns_of eager

end RobustTables.Batch
