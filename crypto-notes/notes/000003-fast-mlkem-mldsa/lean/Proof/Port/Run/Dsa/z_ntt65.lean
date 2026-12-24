import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function z_ntt65 dsaText "fastpq_dsa_z_ntt65_portable" (gathered (zNtt T 64 mldsa65).sig)
end PQ.Dsa.Portable
