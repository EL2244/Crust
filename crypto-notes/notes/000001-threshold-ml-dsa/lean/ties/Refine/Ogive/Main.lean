import Refine.Ogive.Statement
import Refine.Ogive.Proof.Blocks
import Refine.Ogive.Proof.Bodies
import Refine.Ogive.Proof.Chain
import Refine.Ogive.Proof.Circuit.Counts
import Refine.Ogive.Proof.Desk
import Refine.Ogive.Proof.Keygen
import Refine.Ogive.Proof.Lists
import Refine.Ogive.Proof.Making
import Refine.Ogive.Proof.Once.Frees
import Refine.Ogive.Proof.Recover
import Refine.Ogive.Proof.Session
import Refine.Ogive.Proof.Sets
import Refine.Ogive.Proof.Stage
import Refine.Ogive.Witness.Keygen
/-! # The crate ogive computes its specification -/
namespace Refine.Ogive.Main

theorem recovers : Recovers := fun _ hX => ⟨rows_claims, recover_claims hX⟩
theorem generates : Generates := fun _ hX => ⟨_, _, keygen_claims hX⟩
theorem makes : Makes := fun _ hX => pools hX
theorem keeps : Keeps := fun _ hX => ⟨_, blocks_claims hX, lists_claims hX, stage_claims hX, chain_claims hX⟩
theorem coordinates : Coordinates := fun _ hX => ⟨_, _, _, desk_claims hX, session_claims hX⟩
theorem verifies : Verifies := Ogive.verifies
theorem once : Once := Single.once
theorem frees : Frees := Single.frees
theorem approved : Approved := Single.approved
theorem counted : Counted := Circ.counted
theorem hashes : Bodies := bodies_compute
theorem keysRun : KeysRun .three 3 ∧ KeysRun .pairs 4 := Witness.keys_of recovers generates

end Refine.Ogive.Main
