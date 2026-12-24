import Gen.Arm.FrodoSqueeze2
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_squeeze2 : passes arch FrodoAsm.Arm.frodo_squeeze2_mc 224 = true := by
  decide +kernel

theorem fits_frodo_squeeze2 : fits FrodoAsm.Arm.frodo_squeeze2_mc := ⟨_, passes_frodo_squeeze2⟩

end FrodoAsm.Bridge.Arm
