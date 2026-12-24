import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function noise_ntt3 Port.kemText "fastpq_kem_noise_ntt3_portable" (jobs T 0 [noiseNtt 3]).sig
end PQ.Kem.Portable
