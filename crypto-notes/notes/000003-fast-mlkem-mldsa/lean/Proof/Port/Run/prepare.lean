import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function prepare Port.kemText "fastpq_kem_prepare_portable" (jobs T 0 [prepare T]).sig
end PQ.Kem.Portable
