import Refine.OutsideTables.Proof.Keys.Decode
import Refine.OutsideTables.Proof.Keys.Keygen
/-! # Records, shares and key generation -/
namespace Refine.OutsideTables.Proof

theorem recorded_holds : Recorded := Keys.recorded_holds
theorem shared_holds : Shared := Keys.shared_holds
theorem named_holds : Named := Keys.named_holds
theorem generates_holds [outside_tables.Ext] : Generates := Keys.generates_holds
theorem hosts_holds [outside_tables.Ext] : Hosts := Keys.hosts_holds

end Refine.OutsideTables.Proof
