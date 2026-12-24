import Refine.OutsideTables.Proof.Batch.Made
namespace Refine.OutsideTables.Proof

theorem starts_holds [outside_tables.Ext] : Starts := Batch.starts
theorem steps_holds [outside_tables.Ext] : Steps := Batch.steps
theorem finishes_holds [outside_tables.Ext] : Finishes := Batch.finishes

end Refine.OutsideTables.Proof
