import Gen.X86.FrodoShakeRows8
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_shake_rows8 : passes arch FrodoAsm.X86.frodo_shake_rows8_mc 0 = true := by
  decide +kernel

theorem fits_frodo_shake_rows8 : fits FrodoAsm.X86.frodo_shake_rows8_mc := ⟨_, passes_frodo_shake_rows8⟩

end FrodoAsm.Bridge.X86
