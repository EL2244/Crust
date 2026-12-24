import Refine.GlazeJoined.Proof.Prove.KeyProof
import Refine.GlazeJoined.Proof.KeyVerify
/-! # The key block -/
namespace Refine.GlazeJoined

theorem keyBlocks : KeyBlocks := fun w64 L U hU => ⟨fun b h => ⟨Prover.key_commit w64 h, Prover.tie_spec _ _ h.2 U hU,
  Prover.key_prove w64 h U hU⟩, key_verifies w64 L U hU⟩

end Refine.GlazeJoined
