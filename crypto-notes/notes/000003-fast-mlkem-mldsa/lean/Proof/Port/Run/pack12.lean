import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function pack12 Port.kemText "fastpq_kem_pack12_portable" (jobs T 0 [pack12 T]).sig
end PQ.Kem.Portable
