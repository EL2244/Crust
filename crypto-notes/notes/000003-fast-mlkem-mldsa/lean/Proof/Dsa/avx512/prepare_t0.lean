import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine prepare_t0 Code.dsa_avx512 "fastpq_dsa_prepare_t0_avx512" (prepareT0 (x86 16).target 64).sig
lanes prepare_t0.c0 prepare_t0.fn (prepareT0Claim (x86 16))
theorem prepare_t0.means : Means Code.dsa_avx512 "fastpq_dsa_prepare_t0_avx512" (prepareT0 (x86 16).target 64) :=
  prepare_t0.routine (F := noCalls) (prepareT0_done (by decide +kernel) prepare_t0.c0.met)
end PQ.Dsa.avx512
