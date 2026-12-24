import RobustTables.Proof.Boards.Join
import RobustTables.Proof.Boards.Hash
import RobustTables.Proof.Boards.Pads
import RobustTables.Proof.Boards.Swap
import RobustTables.Proof.Boards.Forms
import RobustTables.Proof.Boards.Moves
import RobustTables.Proof.Boards.Rare

/-! # The steps on boards with tests on keys -/
namespace RobustTables.Boards

theorem stepPads' : StepPads' := stepPads'_of pads'
theorem stepLocks' : StepLocks' := stepLocks'_of swap' forms' moves' rare'
theorem stepShut : StepShut := stepShut_of pads' swap' forms' moves' rare' shuts
theorem stepShutEnv : StepShutEnv := stepShutEnv_of stepShut
theorem stepShutFixed : StepShutFixed := stepShutEnv.fixed

end RobustTables.Boards
