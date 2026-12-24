import Refine.MoulinSealedBound.Moves.Witness.Limits
import Refine.MoulinSealedBound.Moves.Witness.Met
import Refine.MoulinSealedBound.Moves.Witness.Starts
import Refine.MoulinSealedBound.Moves.Witness.Stores
import Refine.MoulinSealedBound.Moves.Proof.Whole
/-! # The witnesses and the control of the sealed game on the code, with key generation and resharing -/
namespace Refine.MoulinSealedBound.Moves
theorem met : Met := met_holds
theorem starts : Starts := starts_of moving_holds
theorem refuses : Refuses := refuses_of moving_holds
theorem stores : Stores := stores_of wishes using_holds making_holds moving_holds
theorem exposed_after_move : Exposed := exposed_holds
theorem roomy : Roomy := roomy_holds
theorem one_start_voids : Voids := voids_of starts
end Refine.MoulinSealedBound.Moves
