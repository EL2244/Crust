import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine prepare_t1 Code.dsa_neon "fastpq_dsa_prepare_t1_neon" (prepareT1 (neon).target 160).sig
lanes prepare_t1.c0 prepare_t1.fn (prepareT1Claim (neon))
theorem prepare_t1.means : Means Code.dsa_neon "fastpq_dsa_prepare_t1_neon" (prepareT1 (neon).target 160) :=
  prepare_t1.routine (F := noCalls) (prepareT1_done (by decide +kernel) prepare_t1.c0.met)
end PQ.Dsa.neon
