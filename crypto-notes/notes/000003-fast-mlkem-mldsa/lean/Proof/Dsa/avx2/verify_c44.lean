import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine verify_c44 Code.dsa_avx2 "fastpq_dsa_verify_c44_avx2" (readyC (x86 8).target 64).sig
lanes verify_c44.c0 verify_c44.fn (verifyCClaim (x86 8))
theorem verify_c44.means : Means Code.dsa_avx2 "fastpq_dsa_verify_c44_avx2" (readyC (x86 8).target 64) :=
  verify_c44.routine (F := noCalls) (readyC_done (by decide +kernel) verify_c44.c0.met)
end PQ.Dsa.avx2
