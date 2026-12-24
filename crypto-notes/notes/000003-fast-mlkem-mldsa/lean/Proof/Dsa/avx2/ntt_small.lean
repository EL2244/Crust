import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine ntt_small Code.dsa_avx2 "fastpq_dsa_ntt_small_avx2" (nttSmall (x86 8).target 64).sig
lanes ntt_small.c0 ntt_small.fn (nttSmallClaim (x86 8))
theorem ntt_small.means : Means Code.dsa_avx2 "fastpq_dsa_ntt_small_avx2" (nttSmall (x86 8).target 64).total :=
  ntt_small.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (nttSmall_done (by decide +kernel) ntt_small.c0.met))
end PQ.Dsa.avx2
