import Gen.Arm.FrodoSqueeze4
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_squeeze4 : passes arch FrodoAsm.Arm.frodo_squeeze4_mc 624 = true := by
  decide +kernel

theorem fits_frodo_squeeze4 : fits FrodoAsm.Arm.frodo_squeeze4_mc := ⟨_, passes_frodo_squeeze4⟩

end FrodoAsm.Bridge.Arm
