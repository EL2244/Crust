import Refine.FrazilRobust.Proof.Coordinator.Order
/-! # The claims of Statement.Coordinator -/
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem newOffice_holds [Ext] : Opens' := Bureau.new_spec
theorem rounds_holds [Ext] : Rounds := Bureau.round_spec
theorem officeStarts_holds [Ext] : Starts' := Bureau.starts_spec
theorem tells_holds [Ext] : Tells := Bureau.tells_spec
end Refine.FrazilRobust.Proof
