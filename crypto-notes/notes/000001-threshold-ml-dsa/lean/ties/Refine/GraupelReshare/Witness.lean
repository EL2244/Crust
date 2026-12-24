import Refine.GraupelReshare.Main
import Refine.Graupel.Main
import Refine.GraupelReshare.Witness.GameRun
import Refine.GraupelReshare.Witness.GameJoint
import Refine.GraupelReshare.Witness.GameWon
/-! # The witnesses for the game, with the claims on participants and parties proved -/
namespace Refine.GraupelReshare.Witness
theorem machinesMove : Moves := moves Main.participants Refine.Graupel.Main.parties
end Refine.GraupelReshare.Witness
