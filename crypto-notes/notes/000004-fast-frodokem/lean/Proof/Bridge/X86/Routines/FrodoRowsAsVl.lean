import Gen.X86.FrodoRowsAsVl
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_rows_as_vl : passes arch FrodoAsm.X86.frodo_rows_as_vl_mc 0 = true := by
  decide +kernel

theorem fits_frodo_rows_as_vl : fits FrodoAsm.X86.frodo_rows_as_vl_mc := ⟨_, passes_frodo_rows_as_vl⟩

end FrodoAsm.Bridge.X86
