import Refine.MoulinSealedBound.ChosenMoves.Witness.Limits
import Refine.MoulinSealedBound.ChosenMoves.Witness.Controls
import Refine.MoulinSealedBound.ChosenMoves.Witness.Starts
import Refine.MoulinSealedBound.ChosenMoves.Witness.Beside
import Refine.MoulinSealedBound.ChosenMoves.Proof.Whole
/-! # The witnesses and the control of the sealed game on the code, with key generation and resharing -/
namespace Refine.MoulinSealedBound.ChosenMoves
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
theorem roomy : Roomy := roomy_holds
theorem one_start_voids : Voids := voids_of starts
end Refine.MoulinSealedBound.ChosenMoves
