import Gen.X86.FrodoAesSaVnni
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_sa_vnni : passes arch FrodoAsm.X86.frodo_aes_sa_vnni_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_sa_vnni : fits FrodoAsm.X86.frodo_aes_sa_vnni_mc := ⟨_, passes_frodo_aes_sa_vnni⟩

end FrodoAsm.Bridge.X86
