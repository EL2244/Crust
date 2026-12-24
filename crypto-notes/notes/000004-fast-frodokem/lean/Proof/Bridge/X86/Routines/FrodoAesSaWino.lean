import Gen.X86.FrodoAesSaWino
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_aes_sa_wino : passes arch FrodoAsm.X86.frodo_aes_sa_wino_mc 144 = true := by
  decide +kernel

theorem fits_frodo_aes_sa_wino : fits FrodoAsm.X86.frodo_aes_sa_wino_mc := ⟨_, passes_frodo_aes_sa_wino⟩

end FrodoAsm.Bridge.X86
