import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function mask_ntt17 dsaText "fastpq_dsa_mask_ntt17_portable" (gathered (maskNtt T 64 (2 ^ 17)).sig)
end PQ.Dsa.Portable
