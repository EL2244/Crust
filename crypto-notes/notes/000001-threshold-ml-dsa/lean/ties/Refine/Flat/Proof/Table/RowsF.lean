import Refine.Flat.Proof.Table.Blocks
/-! # The test on the generic rows from 480 on, run by the kernel -/
set_option Elab.async false
namespace Refine.Flat.Table
open Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

theorem rows_5 : below (fun R => blockOk generic 0 (15 + R)) 2 = true := by decide +kernel

end Refine.Flat.Table
