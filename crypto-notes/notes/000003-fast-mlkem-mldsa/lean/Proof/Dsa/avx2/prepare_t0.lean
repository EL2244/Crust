import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine prepare_t0 Code.dsa_avx2 "fastpq_dsa_prepare_t0_avx2" (prepareT0 (x86 8).target 64).sig
lanes prepare_t0.c0 prepare_t0.fn (prepareT0Claim (x86 8))
theorem prepare_t0.means : Means Code.dsa_avx2 "fastpq_dsa_prepare_t0_avx2" (prepareT0 (x86 8).target 64) :=
  prepare_t0.routine (F := noCalls) (prepareT0_done (by decide +kernel) prepare_t0.c0.met)
end PQ.Dsa.avx2
