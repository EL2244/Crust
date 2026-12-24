import Gen.Arm.FrodoSample
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_sample : passes arch FrodoAsm.Arm.frodo_sample_mc 0 = true := by
  decide +kernel

theorem fits_frodo_sample : fits FrodoAsm.Arm.frodo_sample_mc := ⟨_, passes_frodo_sample⟩

end FrodoAsm.Bridge.Arm
