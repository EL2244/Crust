import Refine.FrazilLarge.Proof.Model.Terms
import Refine.FrazilLarge.Proof.Model.Commits
import Refine.FrazilLarge.Proof.Model.Gap
import Refine.FrazilLarge.Proof.Model.Response
import Refine.FrazilLarge.Proof.Model.Rowed
import Refine.FrazilLarge.Proof.Model.Keys
/-! # The claims on single functions of the model -/
namespace Refine.FrazilLarge.Model

theorem numbers_holds : Numbers := numbers
theorem commits_holds : Commits := commits
theorem masked_holds : Masked := fun _ _ _ _ hp h =>
  ⟨gap_trace h, fun m a κ c => ⟨masked_number h m a κ c, response_eq hp h.sizes.2.2.2.2.2.2 m a c⟩⟩
theorem terms_holds : Terms := terms
theorem rowed_holds : Rowed := rowed

end Refine.FrazilLarge.Model
