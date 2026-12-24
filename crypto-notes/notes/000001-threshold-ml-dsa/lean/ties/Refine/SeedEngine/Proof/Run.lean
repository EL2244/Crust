import Refine.SeedEngine.Proof.Run.Join
import Refine.SeedEngine.Proof.Run.Take
import Refine.SeedEngine.Proof.Run.Send
import Refine.SeedEngine.Proof.Run.Gifts
import Refine.SeedEngine.Proof.Run.Tells
import Refine.SeedEngine.Proof.Run.Entries
import Refine.SeedEngine.Proof.Draw
import Refine.SeedEngine.Proof.Check
import Refine.SeedEngine.Proof.Link
import Refine.SeedEngine.Proof.Bundle
/-! # The claims on a run
joins_holds, chainsEntries_holds, finishes_holds, takesGifts_holds and tells_holds stand in the files above. -/
namespace Refine.SeedEngine.Batch.Proof
theorem others : Others := ⟨drawsAll_holds, checked_holds, linkStarts_holds, linkWeighs_holds, linkSums_holds, linkProves_holds,
  linkRows_holds, linkGaps_holds, sendsBundles_holds⟩
theorem takesReplies_holds : TakesReplies := takesReplies_of others
theorem sendsMessages_holds : SendsMessages := sendsMessages_of others
end Refine.SeedEngine.Batch.Proof
