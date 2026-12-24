import Gen.Arm.FrodoAsDot
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_as_dot : passes arch FrodoAsm.Arm.frodo_as_dot_mc 464 = true := by
  decide +kernel

theorem fits_frodo_as_dot : fits FrodoAsm.Arm.frodo_as_dot_mc := ⟨_, passes_frodo_as_dot⟩

end FrodoAsm.Bridge.Arm
