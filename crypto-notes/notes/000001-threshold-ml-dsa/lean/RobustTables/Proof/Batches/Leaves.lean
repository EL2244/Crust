import RobustTables.Proof.Batches.Leaves.Late
import RobustTables.Proof.Batches.Leaves.Hides
import RobustTables.Proof.Batches.Leaves.Split
import RobustTables.Proof.Batches.Leaves.Steady
import RobustTables.Proof.Batches.Leaves.Ordered
import RobustTables.Proof.Batches.Leaves.RunsClosed
import RobustTables.Proof.Batches.Leaves.Calls
import RobustTables.Proof.Batches.Leaves.Joined

/-! # Leaves set late, and the joined bound from the two steps that remain -/
namespace RobustTables.Batch
open Leaves

theorem lateLeaves : LateLeaves := lateLeaves_of hides earlySplit lateSplit (ordered_of steady)
theorem onBatches_of_runs (o : OverRuns) (n : RobustTables.InNumbers) : OnBatches := onBatches_of lateLeaves toRuns o translatorCalls n

end RobustTables.Batch
