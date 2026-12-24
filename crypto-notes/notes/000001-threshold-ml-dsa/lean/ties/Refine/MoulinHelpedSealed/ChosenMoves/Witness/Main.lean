import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Limits
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Controls
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Starts
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Beside
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Bare
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Confirm
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
/-! # The witnesses and the control of the sealed game on the code, with key generation and resharing -/
namespace Refine.MoulinHelpedSealed.ChosenMoves
theorem met : Met := met_holds
theorem starts : Starts := starts_of moving_holds
theorem refuses : Refuses := refuses_of moving_holds
theorem starts_all : StartsAll := starts_all_of making_holds
theorem at_full_size : AtFullSize := full_holds
theorem split : TwoStarts := split_of starts_all
theorem again : Again := again_holds
theorem answers : Answers := answers_of starts_all starts
theorem guard_is_caller : GuardIsCaller := guard_of starts
theorem guard_is_caller_old : GuardIsCallerOld := guard_old_of starts
theorem refused_by_code : RefusedByCode := refused_of making_holds
theorem stores : Stores := stores_of wishes using_holds making_holds moving_holds
theorem stores_beside_chosen_key : StoresBeside := beside_of wishes using_holds making_holds moving_holds
theorem exposed_after_move : Exposed := exposed_holds
theorem starts_from_bare_set : Bare := bare_of starts
theorem confirms_on_code : Confirms := confirms_holds
theorem roomy : Roomy := roomy_holds
theorem one_start_voids : Voids := voids_of starts
end Refine.MoulinHelpedSealed.ChosenMoves
