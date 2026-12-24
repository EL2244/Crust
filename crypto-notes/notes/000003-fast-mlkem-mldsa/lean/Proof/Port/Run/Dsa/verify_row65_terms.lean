import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function verify_row65_terms dsaText "fastpq_dsa_verify_row65_terms_portable" (gathered (verifyRow T 64 mldsa65 0).sig)
end PQ.Dsa.Portable
