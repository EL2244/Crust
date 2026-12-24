import Refine.Digest.Proof.Checked
import Refine.Digest.Proof.Entry
import Refine.Digest.Proof.OnDemand
import Refine.Digest.Proof.Shown
import Refine.Digest.Proof.Signatures
import Refine.Digest.Proof.Stream

/-! The theorems on the crate aggregate-digest. The claims stand in Statement and in the files below it. -/

namespace Refine.Digest.Main

theorem refines : Claim :=
  ⟨constants, matrices, digests, trapdoors, streams, signatures, extraction, checked, roundTrip⟩
theorem entry : EntryAt := entryAt
theorem games : Games := Refine.Digest.games
theorem onDemand : OnDemand := Refine.Digest.onDemand

end Refine.Digest.Main
