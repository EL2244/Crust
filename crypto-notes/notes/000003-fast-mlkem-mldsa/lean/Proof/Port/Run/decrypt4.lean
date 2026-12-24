import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function decrypt4 Port.kemText "fastpq_kem_decrypt4_portable" (jobs T 0 [decrypt 4 5]).sig
end PQ.Kem.Portable
