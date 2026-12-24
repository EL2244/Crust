import Gen.X86.FrodoAesAsAesni
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_as_aesni : passes arch FrodoAsm.X86.frodo_aes_as_aesni_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_as_aesni : fits FrodoAsm.X86.frodo_aes_as_aesni_mc := ⟨_, passes_frodo_aes_as_aesni⟩

end FrodoAsm.Bridge.X86
