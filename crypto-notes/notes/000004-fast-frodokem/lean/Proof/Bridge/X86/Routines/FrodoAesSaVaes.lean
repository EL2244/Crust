import Gen.X86.FrodoAesSaVaes
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_sa_vaes : passes arch FrodoAsm.X86.frodo_aes_sa_vaes_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_sa_vaes : fits FrodoAsm.X86.frodo_aes_sa_vaes_mc := ⟨_, passes_frodo_aes_sa_vaes⟩

end FrodoAsm.Bridge.X86
