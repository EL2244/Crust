import Refine.SeedEngine.Proof.Run
import Refine.SeedEngine.Proof.Run.Safe
/-! # The claim Safe -/
namespace Refine.SeedEngine.Batch.Proof
theorem safe_holds : Safe := safe_of takesReplies_holds sendsMessages_holds
end Refine.SeedEngine.Batch.Proof
