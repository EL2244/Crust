import RobustTables.Proof.Batches.Over.Local.Front
import RobustTables.Proof.Batches.Over.Local.Join

/-! # The drawn pieces may enter the known streams at once -/
namespace RobustTables.Batch.Over

theorem locally : Local := Near.locally_of Near.quietPar Near.joinPar

end RobustTables.Batch.Over
