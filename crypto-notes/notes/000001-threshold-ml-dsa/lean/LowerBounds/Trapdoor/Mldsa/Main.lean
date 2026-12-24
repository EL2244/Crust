import LowerBounds.Trapdoor.Mldsa.Proof.Signer
/-! # Middle layers and wraps at ML-DSA-65: the theorems -/
namespace LowerBounds.Trapdoor.Mldsa
theorem signs : SignsClaim := signs_claim
theorem hasRoom : RoomClaim := room_claim
theorem middle : MiddleClaim := middle_claim
theorem wrap : WrapClaim := wrap_claim
end LowerBounds.Trapdoor.Mldsa
