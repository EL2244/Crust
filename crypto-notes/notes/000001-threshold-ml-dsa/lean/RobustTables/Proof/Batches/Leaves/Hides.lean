import RobustTables.Proof.Batches.Leaves.SaltedFresh
import RobustTables.Proof.Batches.Leaves.SaltedSwap
import RobustTables.Proof.Batches.Leaves.SaltedMoves
import RobustTables.Proof.Batches.Leaves.SaltedRare

/-! # Salted leaves may be set late -/
namespace RobustTables.Batch.Leaves

theorem hides : Hides := hides_of fresh swap moves rare

end RobustTables.Batch.Leaves
