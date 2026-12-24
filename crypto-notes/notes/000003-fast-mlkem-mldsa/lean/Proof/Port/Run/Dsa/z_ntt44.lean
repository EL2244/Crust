import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function z_ntt44 dsaText "fastpq_dsa_z_ntt44_portable" (gathered (zNtt T 64 mldsa44).sig)
end PQ.Dsa.Portable
