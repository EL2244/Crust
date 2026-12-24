import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function encrypt_u3 Port.kemText "fastpq_kem_encrypt_u3_portable" (jobs T 0 [encryptU 3 10]).sig
end PQ.Kem.Portable
