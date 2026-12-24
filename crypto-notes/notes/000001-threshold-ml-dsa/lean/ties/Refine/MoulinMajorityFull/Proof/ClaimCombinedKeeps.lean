import Refine.MoulinMajorityFull.Proof.ClaimFedGame
import Refine.MoulinMajorityFull.Proof.ClaimTie
import MoulinMajority.Proof.PostPlan
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
variable {G : Setup}

theorem relayPlain_passes (k : Kit G) (N : ℕ) {α β : Type} (fin : α → St G → Dn G β) : (relayPlain k N fin).Passes :=
  fun pk => ⟨{ pk := pk }, rfl⟩

end Refine.MoulinMajorityFull
