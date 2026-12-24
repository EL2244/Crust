import MoulinUnaided.Carries.Proof.ClaimMore
import MoulinUnaided.Carries.Proof.SharedDrawn
import MoulinUnaided.Engine.Main
namespace MoulinUnaided

theorem engine_realizes_sharedC : Engine.ClaimSharedC := Engine.claimSharedC
theorem engine_realizes_shared_drawnC : Engine.ClaimSharedDrawnC := Engine.claimSharedDrawnC
end MoulinUnaided
