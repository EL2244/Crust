import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine windows4 Code.dsa_avx512y "fastpq_dsa_windows4_avx512y" (windows (x86 8).target 64 4).sig
lanes windows4.c0 windows4.fn (windowsClaim 4)
lanes windows4.c1 windows4.fn (windowsClaim' (x86 8) 4)
theorem windows4.means : Means Code.dsa_avx512y "fastpq_dsa_windows4_avx512y" (windows (x86 8).target 64 4) :=
  windows4.routine (F := noCalls) (windows_done (by decide +kernel) windows4.c0.met windows4.c1.met)
end PQ.Dsa.avx512y
