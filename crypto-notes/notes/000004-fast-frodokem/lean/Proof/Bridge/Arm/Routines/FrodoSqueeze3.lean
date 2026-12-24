import Gen.Arm.FrodoSqueeze3
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_squeeze3 : passes arch FrodoAsm.Arm.frodo_squeeze3_mc 224 = true := by
  decide +kernel

theorem fits_frodo_squeeze3 : fits FrodoAsm.Arm.frodo_squeeze3_mc := ⟨_, passes_frodo_squeeze3⟩

end FrodoAsm.Bridge.Arm
