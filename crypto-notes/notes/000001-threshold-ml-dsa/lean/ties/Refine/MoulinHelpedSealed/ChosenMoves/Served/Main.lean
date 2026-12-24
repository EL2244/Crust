import Refine.MoulinHelpedSealed.ChosenMoves.Served.Proof
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
/-! # The theorems on calls that serve a key file -/
namespace Refine.MoulinHelpedSealed.ChosenMoves.Served
theorem serves : Serves := serves_of wishes using_holds making_holds moving_holds
theorem follows : Follows := follows_long
end Refine.MoulinHelpedSealed.ChosenMoves.Served
