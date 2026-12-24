import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine ntt_small Code.dsa_neon "fastpq_dsa_ntt_small_neon" (nttSmall (neon).target 160).sig
lanes ntt_small.c0 ntt_small.fn (nttSmallClaim (neon))
theorem ntt_small.means : Means Code.dsa_neon "fastpq_dsa_ntt_small_neon" (nttSmall (neon).target 160).total :=
  ntt_small.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (nttSmall_done (by decide +kernel) ntt_small.c0.met))
end PQ.Dsa.neon
