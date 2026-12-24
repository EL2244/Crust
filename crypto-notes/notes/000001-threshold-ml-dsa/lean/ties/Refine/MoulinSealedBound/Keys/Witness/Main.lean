import Refine.MoulinSealedBound.Keys.Witness.Met
import Refine.MoulinSealedBound.Keys.Witness.Refuses
import Refine.MoulinSealedBound.Keys.Witness.Run
import Refine.MoulinSealedBound.Keys.Witness.Stores
import Refine.MoulinSealedBound.Keys.Proof.Whole
/-! # The witness of the sealed game on the code, with key generation -/
namespace Refine.MoulinSealedBound.Keys
theorem met : Met := met_of making_holds
theorem stores : Stores := stores_holds
theorem signs_on_code : SignsOnCode := signs_of wishes using_holds making_holds
theorem refuses : Refuses := refuses_holds
end Refine.MoulinSealedBound.Keys
