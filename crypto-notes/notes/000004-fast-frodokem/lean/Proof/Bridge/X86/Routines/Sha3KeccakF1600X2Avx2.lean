import Gen.X86.Sha3KeccakF1600X2Avx2
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_sha3_keccak_f1600_x2_avx2 : passes arch FrodoAsm.X86.sha3_keccak_f1600_x2_avx2_mc 832 = true := by
  decide +kernel

theorem fits_sha3_keccak_f1600_x2_avx2 : fits FrodoAsm.X86.sha3_keccak_f1600_x2_avx2_mc := ⟨_, passes_sha3_keccak_f1600_x2_avx2⟩

end FrodoAsm.Bridge.X86
