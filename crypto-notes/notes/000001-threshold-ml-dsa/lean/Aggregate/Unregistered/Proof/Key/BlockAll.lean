import Aggregate.Unregistered.Proof.Key.BlockJoin
import Aggregate.Unregistered.Proof.Key.CountComplete
import Aggregate.Unregistered.Proof.Key.Move
import Aggregate.Unregistered.Proof.Key.Rows
import Aggregate.Unregistered.Proof.Key.RowsPlaced

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ

theorem block_all : BlockStmt := block_of_parts rows_iff count_sound move_sound sys_complete placed

end Aggregate.Circuit.Unregistered
