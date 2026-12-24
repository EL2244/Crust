import LowerBounds.Generic.Proof.Assemble
import LowerBounds.Generic.Proof.Decode
import LowerBounds.Generic.Proof.Asks
import LowerBounds.Generic.Proof.Pad
import LowerBounds.Generic.Proof.Valid
import LowerBounds.Generic.Witness.Real
import LowerBounds.Generic.Witness.Control
/-! # The claims on the whole signer under threshold FHE

The witnesses and controls are in `Witness/`. -/
namespace LowerBounds.Generic

theorem unforgeable : Unforgeable := unforgeable_holds
theorem at_standard : Standard := standard_holds
theorem padded : Padded := padded_holds
theorem to_signer_asks : ToSignerAsks := toSignerAsks
theorem flooding_small : FloodSmall := flood_small
theorem signs : Signs := signs_holds
theorem signs_valid : SignsValid := signsValid_holds
theorem to_prf_asks : ToPrfAsks := toPrfAsks_holds

end LowerBounds.Generic
