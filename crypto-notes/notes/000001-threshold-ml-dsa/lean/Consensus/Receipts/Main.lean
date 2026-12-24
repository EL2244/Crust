import Consensus.Receipts.Proof.Timely
/-! # A chain with receipts as the log of a session: the theorems -/
namespace Consensus.Receipts

theorem holders : Holders := holders_holds
theorem counts : Counts := counts_holds
theorem supplied : Supplied := supplied_holds
theorem windows : Windows := windows_holds

end Consensus.Receipts
