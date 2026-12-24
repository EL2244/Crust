import Refine.FlatRegistered.Statement
import Refine.FlatRegistered.Proof.Same.RegDerive
import Refine.FlatRegistered.Proof.Same.RegMore
import Refine.FlatRegistered.Proof.Same.RegVerify

/-! # The top theorems -/

namespace Refine.FlatRegistered

theorem refines : Claim := ⟨⟨Code.derives, Code.derivesBytes, Code.reg_verifies, Listed.apart⟩, 
  fun ctx text h => Code.formatted_spec ctx text fun c => by have := h c; scalar_tac⟩

theorem refined : Listed.Refined := Listed.refined_of Code.derives Code.reg_verifies

theorem carried : Listed.Carried := Listed.carried_of Code.derives Code.reg_verifies

theorem bound : Listed.Bound := Listed.bound_of Code.derives Code.reg_verifies

theorem averaged : Listed.Averaged := Listed.averaged_of bound

theorem shadows : Listed.Shadows := Listed.shadows_of carried

theorem counted : Listed.Counted := Listed.counted_of Code.derives Code.reg_verifies

end Refine.FlatRegistered
