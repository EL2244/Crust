import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine prepare_t0 Code.dsa_windows "fastpq_dsa_prepare_t0_neon" (prepareT0 (neon).target 160).sig
lanes prepare_t0.c0 prepare_t0.fn (prepareT0Claim (neon))
theorem prepare_t0.means : Means Code.dsa_windows "fastpq_dsa_prepare_t0_neon" (prepareT0 (neon).target 160) :=
  prepare_t0.routine (F := noCalls) (prepareT0_done (by decide +kernel) prepare_t0.c0.met)
end PQ.Dsa.neon
