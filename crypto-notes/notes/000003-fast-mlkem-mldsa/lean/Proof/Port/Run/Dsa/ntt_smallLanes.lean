import Proof.Port.Run.Dsa.ntt_small
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes ntt_small.c0 ntt_small.fn (nttSmallClaim S)
theorem ntt_small.does : Does "fastpq_dsa_ntt_small_portable" { (nttSmall T 64).total with sig := (gathered (nttSmall T 64).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (nttSmall_done (by decide +kernel) ntt_small.c0.met)) ntt_small.found ntt_small.own ntt_small.flat (by kernel_rfl) ntt_small.wf (by decide +kernel)
end PQ.Dsa.Portable
