import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function encrypt_u4 Port.kemText "fastpq_kem_encrypt_u4_portable" (jobs T 0 [encryptU 4 11]).sig
end PQ.Kem.Portable
