import Block.Engine.Proof.Layouts
import Block.Engine.Proof.SharedDrawn
import Block.Engine.Witness.Main
/-! # The theorems on the lattice engine with blocks beside shorter sessions -/
namespace MoulinBlock.Engine

theorem realizes_claim : Claim := claim
theorem realizes_drawn : ClaimDrawn := claimDrawn
theorem realizes_shared : ClaimShared := claimShared
theorem realizes_shared_drawn : ClaimSharedDrawn := claimSharedDrawn
theorem figures : Numbers := numbers
theorem chain_weights : Weights := weights_eq
theorem norm_from_vector : NormFromVector := normFromVector
theorem lists_meet_caps : ListsFit := listsFit
theorem one_triple_fails : OneTripleFails := oneTripleFails
theorem honest_and_controls : Witness.Witnesses := Witness.witnesses
end MoulinBlock.Engine
