import RobustTables.Proof.Boards
import RobustTables.Proof.Ends.Base
import RobustTables.Proof.Ends.Counts
import RobustTables.Proof.Ends.Exact
import RobustTables.Proof.Ends.Join
import RobustTables.Proof.Ends.Noise
import RobustTables.Proof.Ends.Real
import RobustTables.Proof.Ends.Real.Ahead
import RobustTables.Proof.Ends.Relay
import RobustTables.Proof.Ends.Shows
import RobustTables.Proof.Ends.Shut
import RobustTables.Proof.Ends.Side

/-! # From the low game to the base game, and the keys that stay shut -/
namespace RobustTables
open Ends

theorem lowerStep : LowerStep := lowerStep_of (partReal Real.partAhead partSide partPeek) partExact (partRelay partSide partPeek partBase) partCounts
  Boards.stepPads' Boards.stepLocks'
theorem lowShut : LowShut :=
  lowShut_of (partReal Real.partAhead partSide partPeek) (partShut Real.partKeeps partSide partShows) partCounts Boards.stepShutFixed
theorem keysShut_of (a : AheadStep) (b : AfterStep) : KeysShut := Ends.keysShut_of a b lowShut

end RobustTables
