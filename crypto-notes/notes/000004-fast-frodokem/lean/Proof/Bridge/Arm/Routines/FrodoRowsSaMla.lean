import Gen.Arm.FrodoRowsSaMla
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_rows_sa_mla : passes arch FrodoAsm.Arm.frodo_rows_sa_mla_mc 0 = true := by
  decide +kernel

theorem fits_frodo_rows_sa_mla : fits FrodoAsm.Arm.frodo_rows_sa_mla_mc := ⟨_, passes_frodo_rows_sa_mla⟩

end FrodoAsm.Bridge.Arm
