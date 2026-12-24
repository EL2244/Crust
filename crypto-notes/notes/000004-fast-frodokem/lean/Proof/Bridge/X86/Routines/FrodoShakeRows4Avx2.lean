import Gen.X86.FrodoShakeRows4Avx2
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_shake_rows4_avx2 : passes arch FrodoAsm.X86.frodo_shake_rows4_avx2_mc 1696 = true := by
  decide +kernel

theorem fits_frodo_shake_rows4_avx2 : fits FrodoAsm.X86.frodo_shake_rows4_avx2_mc := ⟨_, passes_frodo_shake_rows4_avx2⟩

end FrodoAsm.Bridge.X86
