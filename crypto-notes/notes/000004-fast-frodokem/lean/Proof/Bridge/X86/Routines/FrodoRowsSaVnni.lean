import Gen.X86.FrodoRowsSaVnni
import Proof.Bridge.X86.Fits

namespace FrodoAsm.Bridge.X86

theorem passes_frodo_rows_sa_vnni : passes arch FrodoAsm.X86.frodo_rows_sa_vnni_mc 0 = true := by
  decide +kernel

theorem fits_frodo_rows_sa_vnni : fits FrodoAsm.X86.frodo_rows_sa_vnni_mc := ⟨_, passes_frodo_rows_sa_vnni⟩

end FrodoAsm.Bridge.X86
