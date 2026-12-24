import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function decrypt3 Port.kemText "fastpq_kem_decrypt3_portable" (jobs T 0 [decrypt 3 4]).sig
end PQ.Kem.Portable
