import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function prepare_t0 dsaText "fastpq_dsa_prepare_t0_portable" (gathered (prepareT0 T 64).sig)
end PQ.Dsa.Portable
