import Proof.Port.Run.Dsa.windows4
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes windows4.c0 windows4.fn (windowsClaim 4)
lanes windows4.c1 windows4.fn (windowsClaim' S 4)
theorem windows4.does : Does "fastpq_dsa_windows4_portable" { (windows T 64 4) with sig := (gathered (windows T 64 4).sig) } :=
  Portable.does (windows_done (by decide +kernel) windows4.c0.met windows4.c1.met) windows4.found windows4.own windows4.flat (by kernel_rfl) windows4.wf (by decide +kernel)
end PQ.Dsa.Portable
