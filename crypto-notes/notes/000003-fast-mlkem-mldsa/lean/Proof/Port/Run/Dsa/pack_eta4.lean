import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function pack_eta4 dsaText "fastpq_dsa_pack_eta4_portable" (gathered (packEta T 64 4).sig)
end PQ.Dsa.Portable
