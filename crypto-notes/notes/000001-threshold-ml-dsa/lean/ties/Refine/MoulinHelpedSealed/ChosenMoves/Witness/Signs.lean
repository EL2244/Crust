import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Run
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
/-! # The run on the code that signs -/
namespace Refine.MoulinHelpedSealed.ChosenMoves
theorem signs_on_code : SignsOnCode := Three.signs_of wishes using_holds making_holds moving_holds
theorem secret_won : SecretWon := Three.secret_of_run signs_on_code
end Refine.MoulinHelpedSealed.ChosenMoves
