import MoulinHelped.Proof.Packed.LinkBPlaced
import MoulinHelped.Witness.PackedOnBytes.Spec
noncomputable section
namespace MoulinHelped.ByteMove.PkWit
open Classical Finset Function MoulinHelped MoulinHelped.Byte
variable {G : Setup}

theorem hub_piece (t : Task G) (j : Party G) (n : ℕ) (given : Bool → Party G → MoulinMajority.Vals) :
    hubPiece t j n given = (givenParts t j n (given · j)).flatten := by
  rw [hubPiece, givenParts, List.flatMap_def]
theorem placed : Placed := fun _ t j n given b e => by rw [hub_piece]; exact placed_given t j n _ b e

end MoulinHelped.ByteMove.PkWit
