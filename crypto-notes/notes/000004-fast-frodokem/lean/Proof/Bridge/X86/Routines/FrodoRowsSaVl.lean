import Gen.X86.FrodoRowsSaVl
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_rows_sa_vl : passes arch FrodoAsm.X86.frodo_rows_sa_vl_mc 0 = true := by
  decide +kernel

theorem fits_frodo_rows_sa_vl : fits FrodoAsm.X86.frodo_rows_sa_vl_mc := ⟨_, passes_frodo_rows_sa_vl⟩

end FrodoAsm.Bridge.X86
