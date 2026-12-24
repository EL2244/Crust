import Gen.Arm.FrodoSaMla
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_sa_mla : passes arch FrodoAsm.Arm.frodo_sa_mla_mc 464 = true := by
  decide +kernel

theorem fits_frodo_sa_mla : fits FrodoAsm.Arm.frodo_sa_mla_mc := ⟨_, passes_frodo_sa_mla⟩

end FrodoAsm.Bridge.Arm
