import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function mask_ntt19 dsaText "fastpq_dsa_mask_ntt19_portable" (gathered (maskNtt T 64 (2 ^ 19)).sig)
end PQ.Dsa.Portable
