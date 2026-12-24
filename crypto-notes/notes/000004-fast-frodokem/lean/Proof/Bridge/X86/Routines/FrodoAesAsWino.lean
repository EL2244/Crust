import Gen.X86.FrodoAesAsWino
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_as_wino : passes arch FrodoAsm.X86.frodo_aes_as_wino_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_as_wino : fits FrodoAsm.X86.frodo_aes_as_wino_mc := ⟨_, passes_frodo_aes_as_wino⟩

end FrodoAsm.Bridge.X86
