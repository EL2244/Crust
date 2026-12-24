import Gen.Arm.Sha3KeccakF1600X1Sha3
import Proof.Bridge.Arm.Fits

namespace FrodoAsm.Bridge.Arm

theorem passes_sha3_keccak_f1600_x1_sha3 : passes arch FrodoAsm.Arm.sha3_keccak_f1600_x1_sha3_mc 64 = true := by
  decide +kernel

theorem fits_sha3_keccak_f1600_x1_sha3 : fits FrodoAsm.Arm.sha3_keccak_f1600_x1_sha3_mc := ⟨_, passes_sha3_keccak_f1600_x1_sha3⟩

end FrodoAsm.Bridge.Arm
