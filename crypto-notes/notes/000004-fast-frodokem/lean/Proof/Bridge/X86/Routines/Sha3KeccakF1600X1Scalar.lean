import Gen.X86.Sha3KeccakF1600X1Scalar
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_sha3_keccak_f1600_x1_scalar : passes arch FrodoAsm.X86.sha3_keccak_f1600_x1_scalar_mc 256 = true := by
  decide +kernel

theorem fits_sha3_keccak_f1600_x1_scalar : fits FrodoAsm.X86.sha3_keccak_f1600_x1_scalar_mc := ⟨_, passes_sha3_keccak_f1600_x1_scalar⟩

end FrodoAsm.Bridge.X86
