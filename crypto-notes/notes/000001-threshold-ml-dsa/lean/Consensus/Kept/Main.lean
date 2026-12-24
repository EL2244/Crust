import Consensus.Kept.Proof.Safety
/-! The top theorems on honest parties that keep further duties. -/
namespace Consensus.Kept

theorem safeAndValid : SafeAndValid := safety_kept
theorem usual : Usual := usual_kept
theorem queries : Queries := queries_kept

end Consensus.Kept
