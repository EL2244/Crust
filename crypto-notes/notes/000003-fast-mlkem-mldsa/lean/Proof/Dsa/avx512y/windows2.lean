import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine windows2 Code.dsa_avx512y "fastpq_dsa_windows2_avx512y" (windows (x86 8).target 64 2).sig
lanes windows2.c0 windows2.fn (windowsClaim 2)
lanes windows2.c1 windows2.fn (windowsClaim' (x86 8) 2)
theorem windows2.means : Means Code.dsa_avx512y "fastpq_dsa_windows2_avx512y" (windows (x86 8).target 64 2) :=
  windows2.routine (F := noCalls) (windows_done (by decide +kernel) windows2.c0.met windows2.c1.met)
end PQ.Dsa.avx512y
