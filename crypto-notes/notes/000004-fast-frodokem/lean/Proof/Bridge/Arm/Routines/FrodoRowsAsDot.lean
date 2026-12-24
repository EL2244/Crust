import Gen.Arm.FrodoRowsAsDot
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_frodo_rows_as_dot : passes arch FrodoAsm.Arm.frodo_rows_as_dot_mc 64 = true := by
  decide +kernel

theorem fits_frodo_rows_as_dot : fits FrodoAsm.Arm.frodo_rows_as_dot_mc := ⟨_, passes_frodo_rows_as_dot⟩

end FrodoAsm.Bridge.Arm
