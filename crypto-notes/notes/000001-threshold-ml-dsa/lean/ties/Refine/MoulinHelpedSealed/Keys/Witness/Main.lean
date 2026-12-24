import Refine.MoulinHelpedSealed.Keys.Witness.Met
import Refine.MoulinHelpedSealed.Keys.Witness.Full
import Refine.MoulinHelpedSealed.Keys.Witness.Refuses
import Refine.MoulinHelpedSealed.Keys.Witness.Run
import Refine.MoulinHelpedSealed.Keys.Witness.Stores
import Refine.MoulinHelpedSealed.Keys.Proof.Whole
/-! # The witness of the sealed game on the code, with key generation -/
namespace Refine.MoulinHelpedSealed.Keys
theorem met : Met := met_of making_holds
theorem full_met : FullMet := fullMet
theorem stores : Stores := stores_holds
theorem signs_on_code : SignsOnCode := signs_of wishes using_holds making_holds
theorem secret_won : SecretWon := secret_of_run signs_on_code
theorem refuses : Refuses := refuses_holds
end Refine.MoulinHelpedSealed.Keys
