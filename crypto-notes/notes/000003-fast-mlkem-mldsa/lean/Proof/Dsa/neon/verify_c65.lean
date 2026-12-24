import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine verify_c65 Code.dsa_neon "fastpq_dsa_verify_c65_neon" (readyC (neon).target 160).sig
lanes verify_c65.c0 verify_c65.fn (verifyCClaim (neon))
theorem verify_c65.means : Means Code.dsa_neon "fastpq_dsa_verify_c65_neon" (readyC (neon).target 160) :=
  verify_c65.routine (F := noCalls) (readyC_done (by decide +kernel) verify_c65.c0.met)
end PQ.Dsa.neon
