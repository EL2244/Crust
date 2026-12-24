import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function verify_row44_terms dsaText "fastpq_dsa_verify_row44_terms_portable" (gathered (verifyRow T 64 mldsa44 0).sig)
end PQ.Dsa.Portable
