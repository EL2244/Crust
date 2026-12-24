import MoulinMajority.Proof.AllKeys.ClashAll
import MoulinMajority.Proof.AllKeys.DitherAll
import MoulinMajority.Proof.AllKeys.EndAll
import MoulinMajority.Proof.AllKeys.EnterAll
import MoulinMajority.Proof.AllKeys.HeldAll
import MoulinMajority.Proof.AllKeys.PoolAll
import MoulinMajority.Proof.AllKeys.SetAll
import MoulinMajority.Proof.AllKeys.Summed
import MoulinMajority.Proof.AllKeys.TiltAll
import MoulinMajority.Proof.AllKeys.Top
import MoulinMajority.Witness.AllKeys.All
open MoulinMajority.AllKeys.Witness
namespace MoulinMajority.AllKeys
theorem bound_holds : Bound := bound_of Common.Hop.tools clash guards enters dithers tilts sets swaps ends relays
theorem pooled_holds : Pooled := pooled_of pools counts
theorem claims : Claims := ⟨bound_holds, summed, profile, pooled_holds, held_of bound_holds pooled_holds⟩
theorem security : Claims ∧ Witnesses := ⟨claims, witnesses⟩
end MoulinMajority.AllKeys
