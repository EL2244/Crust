import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine verify_c87 Code.dsa_wide "fastpq_dsa_verify_c87_wide" (readyC (neon).target 160).sig
lanes verify_c87.c0 verify_c87.fn (verifyCClaim (neon))
theorem verify_c87.means : Means Code.dsa_wide "fastpq_dsa_verify_c87_wide" (readyC (neon).target 160) :=
  verify_c87.routine (F := noCalls) (readyC_done (by decide +kernel) verify_c87.c0.met)
end PQ.Dsa.wide
