import Gen.Arm.FrodoPrepMla
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_prep_mla : passes arch FrodoAsm.Arm.frodo_prep_mla_mc 0 = true := by
  decide +kernel

theorem fits_frodo_prep_mla : fits FrodoAsm.Arm.frodo_prep_mla_mc := ⟨_, passes_frodo_prep_mla⟩

end FrodoAsm.Bridge.Arm
