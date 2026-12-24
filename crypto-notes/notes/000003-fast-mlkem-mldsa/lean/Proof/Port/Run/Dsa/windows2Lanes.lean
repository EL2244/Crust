import Proof.Port.Run.Dsa.windows2
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes windows2.c0 windows2.fn (windowsClaim 2)
lanes windows2.c1 windows2.fn (windowsClaim' S 2)
theorem windows2.does : Does "fastpq_dsa_windows2_portable" { (windows T 64 2) with sig := (gathered (windows T 64 2).sig) } :=
  Portable.does (windows_done (by decide +kernel) windows2.c0.met windows2.c1.met) windows2.found windows2.own windows2.flat (by kernel_rfl) windows2.wf (by decide +kernel)
end PQ.Dsa.Portable
