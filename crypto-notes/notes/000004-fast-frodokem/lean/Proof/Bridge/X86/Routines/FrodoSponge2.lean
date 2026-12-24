import Gen.X86.FrodoSponge2
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_sponge2 : passes arch FrodoAsm.X86.frodo_sponge2_mc 0 = true := by
  decide +kernel

theorem fits_frodo_sponge2 : fits FrodoAsm.X86.frodo_sponge2_mc := ⟨_, passes_frodo_sponge2⟩

end FrodoAsm.Bridge.X86
