import Gen.X86.FrodoSample
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_sample : passes arch FrodoAsm.X86.frodo_sample_mc 0 = true := by
  decide +kernel

theorem fits_frodo_sample : fits FrodoAsm.X86.frodo_sample_mc := ⟨_, passes_frodo_sample⟩

end FrodoAsm.Bridge.X86
