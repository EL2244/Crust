import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine prepare_t1 Code.dsa_avx512y "fastpq_dsa_prepare_t1_avx512y" (prepareT1 (x86 8).target 64).sig
lanes prepare_t1.c0 prepare_t1.fn (prepareT1Claim (x86 8))
theorem prepare_t1.means : Means Code.dsa_avx512y "fastpq_dsa_prepare_t1_avx512y" (prepareT1 (x86 8).target 64) :=
  prepare_t1.routine (F := noCalls) (prepareT1_done (by decide +kernel) prepare_t1.c0.met)
end PQ.Dsa.avx512y
