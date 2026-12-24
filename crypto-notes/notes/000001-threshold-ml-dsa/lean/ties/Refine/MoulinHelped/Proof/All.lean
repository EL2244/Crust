import Refine.MoulinHelped.Join.Plain
import Refine.MoulinHelped.Proof.Coordinator.All
import Refine.MoulinHelped.Proof.Decode.All
import Refine.MoulinHelped.Proof.Key.Claim
import Refine.MoulinHelped.Proof.Prepare.Claim
open MoulinHelped
/-! # The claims together -/
noncomputable section
namespace Refine.Helped
open Refine.Helped.Coordinator
variable {G : Setup} (X : Tables)

theorem batch_all (hw : System.Platform.numBits = 64) (L : Laid G) (S : Sized X.K) : BatchClaim X G := batch_claim X L S hw
theorem party_all : PartyClaim := fun hw _ X L S => ⟨Key.keygen_claim hw L S, Reshare.reshare_claim hw L S, batch_all X hw L S, storage X L,
  Own.keyGen_refuses X, Own.reshare_refuses X, Own.batch_refuses X⟩
theorem claim : Refine.MoulinHelped.Claim :=
  ⟨party_all, coordinator_claim, Plan.selector_claim, transfer party_all, Fed.bounded_of real_held (transfer party_all),
    unforgeable_of (transfer party_all), fromKeyOnly_of party_all⟩
end Refine.Helped
