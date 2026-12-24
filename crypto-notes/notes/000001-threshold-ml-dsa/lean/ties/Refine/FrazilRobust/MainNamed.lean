import Refine.FrazilRobust.Proof.Binds
import Refine.FrazilRobust.Proof.Sums
/-! # The theorems on digests, labels and sums of frazil-robust -/
namespace Refine.FrazilRobust.Main

theorem named : Named := Binding.named_holds
theorem summed : Summed := Adding.summed_holds

end Refine.FrazilRobust.Main
