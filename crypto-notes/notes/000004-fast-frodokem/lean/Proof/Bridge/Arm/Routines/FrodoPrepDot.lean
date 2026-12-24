import Gen.Arm.FrodoPrepDot
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_prep_dot : passes arch FrodoAsm.Arm.frodo_prep_dot_mc 0 = true := by
  decide +kernel

theorem fits_frodo_prep_dot : fits FrodoAsm.Arm.frodo_prep_dot_mc := ⟨_, passes_frodo_prep_dot⟩

end FrodoAsm.Bridge.Arm
