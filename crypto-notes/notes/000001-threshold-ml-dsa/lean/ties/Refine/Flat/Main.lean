import Refine.Flat.Proof.Own.Verify
import Refine.Flat.Proof.Own.Holds
import Refine.Flat.Proof.Game.More
import Refine.Flat.Proof.Game.Cells

/-! # The top theorems -/

namespace Refine.Flat

theorem refines : Claim := ⟨holds, holdsBytes, ownListed, formats, Code.verifies, apart, keptParts, framed⟩

theorem refined : Refined := refined_of holds ownListed Code.verifies

theorem carried : Carried := carried_of holds ownListed Code.verifies

theorem bound : Bound := bound_of holds ownListed Code.verifies

theorem averaged : Averaged := averaged_of bound

theorem shadows : Shadows := shadows_of carried

theorem counted : Counted := counted_of holds ownListed Code.verifies

end Refine.Flat
