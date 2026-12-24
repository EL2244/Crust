import Refine.MoulinSealedBound.Chosen.Proof.Top
import Refine.MoulinSealedBound.Chosen.Proof.Using
import Refine.MoulinSealedBound.Chosen.Proof.Making
import Refine.MoulinSealedBound.Chosen.Proof.Replies
/-! # What is won on the code is won on bytes -/
namespace Refine.MoulinSealedBound.Chosen
theorem making_holds : MakingPart := making_of repliesPart
theorem transfer_holds : Transfer := transfer_of wishes using_holds making_holds
end Refine.MoulinSealedBound.Chosen
