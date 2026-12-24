import MoulinUnaided.Carries.Proof.Claim
import MoulinUnaided.Carries.Proof.Drawn
import MoulinUnaided.Engine.Main
namespace MoulinUnaided

theorem engine_realizesC : Engine.ClaimC := Engine.claimC
theorem engine_realizes_drawnC : Engine.ClaimDrawnC := Engine.claimDrawnC
end MoulinUnaided
