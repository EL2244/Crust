import RobustTables.Proof.Ahead.Matched
import RobustTables.Proof.Ahead.Flat
import RobustTables.Proof.Ahead.Nest
import RobustTables.Proof.Ahead.Keeps
import RobustTables.Proof.Ahead.Swap
import RobustTables.Proof.Ahead.Rare
import RobustTables.Proof.Ahead.Counts
import RobustTables.Proof.Ahead.Opens
import RobustTables.Proof.Ahead.Later
import RobustTables.Proof.Ahead.Leafs
import RobustTables.Proof.Ahead.Merge
import RobustTables.Proof.Ahead.Real
import RobustTables.Proof.Ahead.Feigned

/-! # The step ahead of the message, from its parts -/
namespace RobustTables
open Ahead

theorem aheadStep : AheadStep :=
  aheadStep_of (swap_of rematch) rare (opens_of Ahead.keeps) (leafs_of Ahead.keeps rematch) (later_of Ahead.keeps) (merge_of Ahead.keeps rematch)
    (real_of Ahead.keeps rematch flat) (feigned_of Ahead.keeps rematch flat nest) counts

end RobustTables
