import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function encrypt_v3 Port.kemText "fastpq_kem_encrypt_v3_portable" (jobs T 0 [encryptV 3 4]).sig
end PQ.Kem.Portable
