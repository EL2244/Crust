import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine verify_c87 Code.dsa_avx2 "fastpq_dsa_verify_c87_avx2" (readyC (x86 8).target 64).sig
lanes verify_c87.c0 verify_c87.fn (verifyCClaim (x86 8))
theorem verify_c87.means : Means Code.dsa_avx2 "fastpq_dsa_verify_c87_avx2" (readyC (x86 8).target 64) :=
  verify_c87.routine (F := noCalls) (readyC_done (by decide +kernel) verify_c87.c0.met)
end PQ.Dsa.avx2
