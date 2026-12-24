import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function encrypt_v2 Port.kemText "fastpq_kem_encrypt_v2_portable" (jobs T 0 [encryptV 2 4]).sig
end PQ.Kem.Portable
