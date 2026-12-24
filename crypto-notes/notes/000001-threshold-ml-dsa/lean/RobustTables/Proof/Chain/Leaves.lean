import RobustTables.Proof.Chain.Leaves.Late
import RobustTables.Proof.Chain.Leaves.Split
import RobustTables.Proof.Chain.Leaves.Ordered
import RobustTables.Proof.Chain.Leaves.Runs
import RobustTables.Proof.Batches.Leaves.Hides

/-! # Batches and the run for `u` on messages: leaves may be set late -/
namespace RobustTables.Chain

theorem lateLeaves : LateLeaves := Leaves.lateLeaves_of Batch.Leaves.hides Leaves.earlySplit Leaves.lateSplit Leaves.ordered

end RobustTables.Chain
