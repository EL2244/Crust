import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function prepare_t1 dsaText "fastpq_dsa_prepare_t1_portable" (gathered (prepareT1 T 64).sig)
end PQ.Dsa.Portable
