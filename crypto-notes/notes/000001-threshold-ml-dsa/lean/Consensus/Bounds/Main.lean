import Consensus.Bounds.Proof.Counts
import Consensus.Bounds.Proof.Restore
/-! # Bounds that any chain meets: the theorems -/
namespace Consensus.Bounds

theorem longRange : LongRange := longRange_holds
theorem longRangeForges : LongRangeForges := longRangeForges_holds
theorem restore : Restore := restore_holds
theorem skipLinks : SkipLinks := skipLinks_holds
theorem blameBits : BlameBits := blameBits_holds
theorem blameSizes : BlameSizes := blameSizes_holds
theorem splitVote : SplitVote := splitVote_holds
theorem healing : Healing := healing_holds
theorem restoreRun : RestoreRun := restoreRun_holds

end Consensus.Bounds
