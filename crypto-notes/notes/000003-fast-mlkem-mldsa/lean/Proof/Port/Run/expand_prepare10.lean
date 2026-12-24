import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function expand_prepare10 Port.kemText "fastpq_kem_expand_prepare10_portable" (jobs T 0 [expandPrepare 10]).sig
end PQ.Kem.Portable
