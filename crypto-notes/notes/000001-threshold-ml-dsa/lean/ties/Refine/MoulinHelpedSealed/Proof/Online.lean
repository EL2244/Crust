import Refine.MoulinHelpedSealed.Proof.OnlineSign
import Refine.MoulinHelpedSealed.Proof.Short
/-! # The claim on online phases -/
namespace Refine.MoulinHelpedSealed
theorem onlinePart : OnlinePart := onlinePart_of fun _ _ F g => ⟨Online.Quick F, Online.briefly g⟩
end Refine.MoulinHelpedSealed
