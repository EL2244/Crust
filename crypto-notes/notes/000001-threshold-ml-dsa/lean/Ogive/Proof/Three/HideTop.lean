import Ogive.Proof.Three.HideJoin
import Ogive.Proof.Three.HideLate
import Ogive.Proof.Three.HideAnswers
import Ogive.Proof.Three.HideAnswersSpares
import Ogive.Proof.Three.HideCount
import Ogive.Proof.Three.HideEarly
import Ogive.Proof.Three.HideEnd
import Ogive.Proof.Three.HideOpen
import Ogive.Proof.Three.HideTake
import Ogive.Proof.Three.HideList
import Ogive.Proof.Three.HideScore
import Ogive.Proof.Three.HideRelease
import Ogive.Proof.Three.TidyClosed
/-! # Three signers: collisions, late preimages and hidden values -/
namespace Ogive.Three.Proof
open Hide
theorem hides : Hides := hides_of (joins tidies answers spares keeps_early keeps_opening keeps_taking keeps_listing keeps_scoring keeps_giving ends counts) Late.leaves
end Ogive.Three.Proof
