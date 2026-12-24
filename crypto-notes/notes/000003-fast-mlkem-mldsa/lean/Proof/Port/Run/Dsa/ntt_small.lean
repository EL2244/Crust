import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function ntt_small dsaText "fastpq_dsa_ntt_small_portable" (gathered (nttSmall T 64).sig)
end PQ.Dsa.Portable
