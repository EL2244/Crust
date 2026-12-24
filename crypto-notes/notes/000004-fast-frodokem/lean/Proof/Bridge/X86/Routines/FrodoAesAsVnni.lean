import Gen.X86.FrodoAesAsVnni
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_as_vnni : passes arch FrodoAsm.X86.frodo_aes_as_vnni_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_as_vnni : fits FrodoAsm.X86.frodo_aes_as_vnni_mc := ⟨_, passes_frodo_aes_as_vnni⟩

end FrodoAsm.Bridge.X86
