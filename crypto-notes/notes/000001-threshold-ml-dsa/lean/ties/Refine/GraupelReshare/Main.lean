import Refine.GraupelReshare.Proof.Start
import Refine.GraupelReshare.Proof.Join
import Refine.GraupelReshare.Proof.Points
import Refine.GraupelReshare.Proof.Store
import Refine.GraupelReshare.Proof.Coordinator
import Refine.GraupelReshare.Proof.Game
import Refine.GraupelReshare.Proof.Unforgeable
import Refine.GraupelReshare.Witness.Run
import Refine.Graupel.Main
/-! # The crate graupel-reshare refines the model of resharing: the theorems -/
namespace Refine.GraupelReshare.Main
theorem participants : Participants :=
  ⟨fun C c g r h => ⟨startsOld C c g r h, startsNew C c g r h, joins C c g r h, hands C c g r h, adds C c g r h, weighs C c g r h,
    lists C c g r h, stores C c g r h⟩, refusesCommittees, marks, signs⟩
theorem refines : Claim := ⟨participants, coordinates, taken_spec⟩
theorem hashes : Hash.Claim := Hash.claim
/-- A forger against machines that sign and reshare by the crates' calls gives one against the model. -/
theorem carried : Carried := carried_of Refine.Graupel.Main.parties participants
theorem unforgeable : Unforgeable := unforgeable_of carried
theorem from_cca_and_lattices : FromCcaAndLattices := fromCcaAndLattices_of carried
theorem reaches : Witness.Reaches := Witness.reaches participants
theorem control : Witness.Control := Witness.control participants
end Refine.GraupelReshare.Main
