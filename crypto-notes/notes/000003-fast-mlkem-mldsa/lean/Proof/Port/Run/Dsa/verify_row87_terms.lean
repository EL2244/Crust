import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function verify_row87_terms dsaText "fastpq_dsa_verify_row87_terms_portable" (gathered (verifyRow T 64 mldsa87 0).sig)
end PQ.Dsa.Portable
