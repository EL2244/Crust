import Refine.MoulinSealedBound.Keys.Proof.Top
import Refine.MoulinSealedBound.Keys.Proof.Using
import Refine.MoulinSealedBound.Keys.Proof.Making
import Refine.MoulinSealedBound.Keys.Proof.Replies
/-! # What is won on the code is won on bytes -/
namespace Refine.MoulinSealedBound.Keys
theorem making_holds : MakingPart := making_of repliesPart
theorem transfer_holds : Transfer := transfer_of wishes using_holds making_holds
end Refine.MoulinSealedBound.Keys
