import Gen.X86.FrodoShakeRows4Vl
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_shake_rows4_vl : passes arch FrodoAsm.X86.frodo_shake_rows4_vl_mc 0 = true := by
  decide +kernel

theorem fits_frodo_shake_rows4_vl : fits FrodoAsm.X86.frodo_shake_rows4_vl_mc := ⟨_, passes_frodo_shake_rows4_vl⟩

end FrodoAsm.Bridge.X86
