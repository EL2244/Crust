import Refine.OutsideTables.Proof.Coordinator.Batches
import Refine.OutsideTables.Proof.Coordinator.Round
import Refine.OutsideTables.Proof.Coordinator.Verifies
/-! # The coordinator -/
namespace Refine.OutsideTables.Proof

theorem fields_holds [outside_tables.Ext] : Desk.Fields := Desk.Proof.fields
theorem batches_holds [outside_tables.Ext] : Desk.Batches := Desk.Proof.batches
theorem lists_holds [outside_tables.Ext] : Desk.Lists := Desk.Proof.lists
theorem verifies_holds : Desk.Verifies := Desk.Proof.verifies

end Refine.OutsideTables.Proof
