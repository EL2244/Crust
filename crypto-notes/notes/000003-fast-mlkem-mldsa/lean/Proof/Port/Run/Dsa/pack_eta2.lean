import Proof.Port.DsaJobs
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
c_function pack_eta2 dsaText "fastpq_dsa_pack_eta2_portable" (gathered (packEta T 64 2).sig)
end PQ.Dsa.Portable
