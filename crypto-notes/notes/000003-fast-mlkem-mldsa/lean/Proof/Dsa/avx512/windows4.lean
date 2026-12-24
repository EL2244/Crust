import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine windows4 Code.dsa_avx512 "fastpq_dsa_windows4_avx512" (windows (x86 16).target 64 4).sig
lanes windows4.c0 windows4.fn (windowsClaim 4)
lanes windows4.c1 windows4.fn (windowsClaim' (x86 16) 4)
theorem windows4.means : Means Code.dsa_avx512 "fastpq_dsa_windows4_avx512" (windows (x86 16).target 64 4) :=
  windows4.routine (F := noCalls) (windows_done (by decide +kernel) windows4.c0.met windows4.c1.met)
end PQ.Dsa.avx512
