import Proof.Link.Calls
import Proof.Port.Run.Keccak
import TCB.Portable
import Proof.Port.Touching
/-! # SHA-3 on the portable target -/
namespace PQ
open Sha3 Port
theorem sha3_portable : ∃ Is, Proper Is ∧ Port.Proved Port.library fun _ : Perm => api Is "portable" :=
  ⟨@Stands, stands_proper, Port.proved (hashing one136 one168) (fun _ _ _ _ _ => (hashing one136 one168).sha3)
    ((Sha3.blind (pair_in (by decide +kernel))).mono fun _ _ _ o f μ r => o f μ (.inr r))⟩
end PQ
