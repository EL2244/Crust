import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function decrypt2 Port.kemText "fastpq_kem_decrypt2_portable" (jobs T 0 [decrypt 2 4]).sig
end PQ.Kem.Portable
