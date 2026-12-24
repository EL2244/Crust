import Refine.MoulinHelpedSealed.Keys.Proof.Top
import Refine.MoulinHelpedSealed.Keys.Proof.Using
import Refine.MoulinHelpedSealed.Keys.Proof.Making
import Refine.MoulinHelpedSealed.Keys.Proof.Replies
/-! # What is won on the code is won on bytes -/
namespace Refine.MoulinHelpedSealed.Keys
theorem making_holds : MakingPart := making_of repliesPart
theorem transfer_holds : Transfer := transfer_of wishes using_holds making_holds
end Refine.MoulinHelpedSealed.Keys
