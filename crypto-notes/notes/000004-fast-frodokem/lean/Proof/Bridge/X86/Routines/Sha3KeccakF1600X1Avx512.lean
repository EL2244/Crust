import Gen.X86.Sha3KeccakF1600X1Avx512
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_sha3_keccak_f1600_x1_avx512 : passes arch FrodoAsm.X86.sha3_keccak_f1600_x1_avx512_mc 0 = true := by
  decide +kernel

theorem fits_sha3_keccak_f1600_x1_avx512 : fits FrodoAsm.X86.sha3_keccak_f1600_x1_avx512_mc := ⟨_, passes_sha3_keccak_f1600_x1_avx512⟩

end FrodoAsm.Bridge.X86
