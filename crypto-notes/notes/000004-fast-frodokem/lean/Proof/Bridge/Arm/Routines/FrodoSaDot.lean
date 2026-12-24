import Gen.Arm.FrodoSaDot
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_sa_dot : passes arch FrodoAsm.Arm.frodo_sa_dot_mc 464 = true := by
  decide +kernel

theorem fits_frodo_sa_dot : fits FrodoAsm.Arm.frodo_sa_dot_mc := ⟨_, passes_frodo_sa_dot⟩

end FrodoAsm.Bridge.Arm
