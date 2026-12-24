import MoulinUnaided.Proof.EngineSharedDrawn
import MoulinUnaided.Witness.Engine
/-! # The theorems on the lattice engine -/
namespace MoulinUnaided

theorem engine_realizes : Engine.Claim := Engine.claim
theorem engine_realizes_drawn : Engine.ClaimDrawn := Engine.claimDrawn
theorem engine_realizes_shared : Engine.ClaimShared := Engine.claimShared
theorem engine_realizes_shared_drawn : Engine.ClaimSharedDrawn := Engine.claimSharedDrawn
theorem engine_numbers : Engine.Numbers := Engine.numbers
theorem engine_witnesses : Engine.Witness.Witnesses := Engine.Witness.witnesses
end MoulinUnaided
