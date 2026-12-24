import Reshare.Proof.Copies
import Reshare.Proof.Rooms
import Reshare.Proof.Space

/-! The claims on what a cut write or a copy leaves on a disk. -/

namespace Reshare

theorem wholeWrites : Rooms.Claim := Rooms.claim

theorem copiesFound : Copies.Claim := Copies.claim

theorem nothingLeft : Space.Claim := Space.claim

end Reshare
