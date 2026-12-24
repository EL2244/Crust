import Gen.X86.FrodoAesAsVaes
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_as_vaes : passes arch FrodoAsm.X86.frodo_aes_as_vaes_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_as_vaes : fits FrodoAsm.X86.frodo_aes_as_vaes_mc := ⟨_, passes_frodo_aes_as_vaes⟩

end FrodoAsm.Bridge.X86
