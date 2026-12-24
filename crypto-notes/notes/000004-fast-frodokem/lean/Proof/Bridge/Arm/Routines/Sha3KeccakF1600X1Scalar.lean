import Gen.Arm.Sha3KeccakF1600X1Scalar
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_sha3_keccak_f1600_x1_scalar : passes arch FrodoAsm.Arm.sha3_keccak_f1600_x1_scalar_mc 128 = true := by
  decide +kernel

theorem fits_sha3_keccak_f1600_x1_scalar : fits FrodoAsm.Arm.sha3_keccak_f1600_x1_scalar_mc := ⟨_, passes_sha3_keccak_f1600_x1_scalar⟩

end FrodoAsm.Bridge.Arm
