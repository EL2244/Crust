import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine verify_c65 Code.dsa_avx512 "fastpq_dsa_verify_c65_avx512" (readyC (x86 16).target 64).sig
lanes verify_c65.c0 verify_c65.fn (verifyCClaim (x86 16))
theorem verify_c65.means : Means Code.dsa_avx512 "fastpq_dsa_verify_c65_avx512" (readyC (x86 16).target 64) :=
  verify_c65.routine (F := noCalls) (readyC_done (by decide +kernel) verify_c65.c0.met)
end PQ.Dsa.avx512
