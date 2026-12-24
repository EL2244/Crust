import Resets.Proof.Reuse
import Resets.Proof.Signs
import Resets.Proof.Containment
import Resets.Proof.Keyed
import Resets.Proof.Named
/-! # Copies, resets and repeated coins: the top theorems -/
namespace Resets
theorem reuse : Reuse := reuse_holds
theorem twice : Twice := twice_holds
theorem signs : Signs := signs_holds
theorem containment : Containment := containment_holds
theorem guarded : Guarded := guarded_holds
theorem keyed : Keyed := keyed_holds
theorem sealed : Sealed := sealed_holds
theorem padded : Padded := padded_holds
theorem keyedDigests : KeyedDigests := keyedDigests_holds
theorem paddedDigests : PaddedDigests := paddedDigests_holds
theorem keyedNamed : KeyedNamed := keyedNamed_holds
theorem paddedNamed : PaddedNamed := paddedNamed_holds
end Resets
