import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function encrypt_v4 Port.kemText "fastpq_kem_encrypt_v4_portable" (jobs T 0 [encryptV 4 5]).sig
end PQ.Kem.Portable
