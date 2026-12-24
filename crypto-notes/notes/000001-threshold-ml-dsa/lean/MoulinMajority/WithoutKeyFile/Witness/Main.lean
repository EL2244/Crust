import MoulinMajority.WithoutKeyFile.Witness.Signing
import MoulinMajority.WithoutKeyFile.Witness.Resharing
/-! # The theorems -/
namespace MoulinMajority.WithoutKeyFile.Approvals.Witness
theorem blank_refused : Refused := refused
theorem gated_refuses : GatedRefuses := gatedRefuses
theorem signs : Signs := ByteMove.Run.Sign.NoKeyFile.signs
theorem reshares : Reshares := ByteMove.Hand.NoKeyFile.reshares
end MoulinMajority.WithoutKeyFile.Approvals.Witness
