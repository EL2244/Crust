import Refine.Flat203.Statement
import Refine.Flat203.Proof.Own.Verify
import Refine.Flat203.Proof.Own.Holds
import Refine.Flat203.Proof.Game.More
import Refine.Flat203.Proof.Same.RegDerive
import Refine.Flat203.Proof.Same.RegMore
import Refine.Flat203.Proof.Same.RegVerify

/-! # The top theorems -/

namespace Refine.Flat203

theorem refines : Refines := ⟨holds, holdsBytes, ownListed, formats, Code.verifies, apart, keptParts, framed⟩

theorem refined : Refined := refined_of holds ownListed Code.verifies

theorem carried : Carried := carried_of holds ownListed Code.verifies

theorem wholeBound : WholeBound := wholeBound_of holds ownListed Code.verifies

theorem halfBound : HalfBound := halfBound_of holds ownListed Code.verifies

theorem averaged : Averaged := averaged_of wholeBound halfBound

theorem shadows : Shadows := shadows_of carried

theorem counted : Counted := counted_of holds ownListed Code.verifies

theorem registeredRefines : Listed.Claim := ⟨Code.derives, Code.derivesBytes, Code.reg_verifies, Listed.apart⟩

theorem registeredRefined : Listed.Refined := Listed.refined_of Code.derives Code.reg_verifies

theorem registeredCarried : Listed.Carried := Listed.carried_of Code.derives Code.reg_verifies

theorem registeredBound : Listed.Bound := Listed.bound_of Code.derives Code.reg_verifies

theorem registeredAveraged : Listed.Averaged := Listed.averaged_of registeredBound

theorem registeredShadows : Listed.Shadows := Listed.shadows_of registeredCarried

theorem registeredCounted : Listed.Counted := Listed.counted_of Code.derives Code.reg_verifies

end Refine.Flat203
