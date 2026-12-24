import Refine.FrazilLarge.Proof.Binds
import Refine.FrazilLarge.Proof.Messages
/-! # The theorems on digests, labels and messages of frazil-large -/
namespace Refine.FrazilLarge.Main

theorem named : Named := Binding.named_holds
theorem sent : Model.Sent := Model.sent_holds

end Refine.FrazilLarge.Main
