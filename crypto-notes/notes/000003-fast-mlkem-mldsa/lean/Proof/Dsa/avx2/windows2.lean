import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine windows2 Code.dsa_avx2 "fastpq_dsa_windows2_avx2" (windows (x86 8).target 64 2).sig
lanes windows2.c0 windows2.fn (windowsClaim 2)
lanes windows2.c1 windows2.fn (windowsClaim' (x86 8) 2)
theorem windows2.means : Means Code.dsa_avx2 "fastpq_dsa_windows2_avx2" (windows (x86 8).target 64 2) :=
  windows2.routine (F := noCalls) (windows_done (by decide +kernel) windows2.c0.met windows2.c1.met)
end PQ.Dsa.avx2
