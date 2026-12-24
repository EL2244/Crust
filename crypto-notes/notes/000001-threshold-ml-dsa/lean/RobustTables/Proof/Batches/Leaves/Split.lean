import RobustTables.Proof.Batches.Leaves.SplitTurns
import RobustTables.Proof.Batches.Leaves.SplitTop

/-! # Leaves set late: both games are the caller against its hosts -/
namespace RobustTables.Batch.Leaves

theorem earlySplit : EarlySplit := earlySplit_of turns
theorem lateSplit : LateSplit := lateSplit_of turns

end RobustTables.Batch.Leaves
