import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function encrypt_u2 Port.kemText "fastpq_kem_encrypt_u2_portable" (jobs T 0 [encryptU 2 10]).sig
end PQ.Kem.Portable
